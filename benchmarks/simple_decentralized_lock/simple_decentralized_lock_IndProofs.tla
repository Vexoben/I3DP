---- MODULE simple_decentralized_lock_IndProofs ----
EXTENDS simple_decentralized_lock, TLAPS

\* I3DP result source:
\* outputs/benchmarks/simple_decentralized_lock.out
\* Proof uses TypeOK.

StrConj_0 ==
  has_lock # {} => message = {}

StrConj_1 ==
  \A src, dst \in Node : \A s2, d2 \in Node : (<<src,dst>> \in message /\ <<s2,d2>> \in message) => (src = s2 /\ dst = d2)

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ has_lock # {} => message = {}
  /\ \A src, dst \in Node : \A s2, d2 \in Node : (<<src,dst>> \in message /\ <<s2,d2>> \in message) => (src = s2 /\ dst = d2)

THEOREM Init => IndAuto
  BY DEF Init, Next, IndAuto, TypeOK, Safety, StrConj_0, StrConj_1

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E src, dst \in Node : Send(src, dst)
    <2>1. PICK src, dst \in Node : Send(src, dst)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Send
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Safety, StrConj_0, Send
    <2>4. has_lock' = {}
      BY <2>1, Z3 DEF IndAuto, TypeOK, Safety, Send
    <2>5. StrConj_0'
      BY <2>4 DEF StrConj_0
    <2>6. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, TypeOK, StrConj_0, StrConj_1, Send
    <2>7. QED
      BY <2>2, <2>3, <2>5, <2>6 DEF IndAuto, TypeOK, Safety, StrConj_0, StrConj_1
  <1>2. CASE \E src, dst \in Node : Recv(src, dst)
    <2>1. PICK src, dst \in Node : Recv(src, dst)
      BY <1>2
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Recv
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, Recv
    <2>4. StrConj_0'
      <3>1. ~ \E s2, d2 \in Node : <<s2, d2>> \in message'
        <4> SUFFICES ASSUME NEW s2 \in Node,
                             NEW d2 \in Node,
                             <<s2, d2>> \in message'
                     PROVE FALSE
          OBVIOUS
        <4>1. <<src, dst>> \in message
          BY <2>1 DEF Recv
        <4>2. <<s2, d2>> \in message
          BY <2>1, Z3 DEF Recv
        <4>3. src = s2 /\ dst = d2
          BY <4>1, <4>2 DEF IndAuto, StrConj_1
        <4>4. FALSE
          BY <2>1, <4>3, Z3 DEF Recv
        <4>5. QED
          BY <4>4
      <3>2. message' \subseteq (Node \X Node)
        BY <2>2 DEF TypeOK
      <3>3. message' = {}
        BY <3>1, <3>2, Z3
      <3>4. QED
        BY <3>3 DEF StrConj_0
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, TypeOK, StrConj_1, Recv
    <2>6. QED
      BY <2>2, <2>3, <2>4, <2>5 DEF IndAuto, TypeOK, Safety, StrConj_0, StrConj_1
  <1>3. QED
    BY <1>1, <1>2 DEF Next

====
