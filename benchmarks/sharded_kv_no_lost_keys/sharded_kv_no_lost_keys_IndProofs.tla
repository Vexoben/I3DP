---- MODULE sharded_kv_no_lost_keys_IndProofs ----
EXTENDS sharded_kv_no_lost_keys, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/sharded_kv_no_lost_keys.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A n \in Node : \A k \in Key : k \notin owner[n] => table[n][k] = Nil

StrConj_1 ==
  \A k \in Key : \A i, j \in Node : (k \in owner[i] /\ k \in owner[j]) => i = j

StrConj_2 ==
  \A k \in Key : \A m1, m2 \in transfer_msg : (m1[2] = k /\ m2[2] = k) => m1 = m2

StrConj_3 ==
  \A k \in Key : (\E n \in Node : k \in owner[n]) => (\A msg \in transfer_msg : msg[2] # k)

StrConj_4 ==
  \A k \in Key : (\E n \in Node : k \in owner[n]) \/ (\E n \in Node, v \in Value : <<n,k,v>> \in transfer_msg)

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2
  /\ StrConj_3
  /\ StrConj_4

ASSUME NilType == Nil \notin Value

THEOREM Init => IndAuto
  BY DEF Init, IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, StrConj_4

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E k \in Key, v \in Value, n_old, n_new \in Node : Reshard(k, v, n_old, n_new)
    <2>1. PICK k \in Key, v \in Value, n_old, n_new \in Node : Reshard(k, v, n_old, n_new)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Reshard
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, Reshard
    <2>4. table \in [Node -> [Key -> Value \cup {Nil}]]
      BY DEF IndAuto, TypeOK
    <2>5. owner \in [Node -> SUBSET Key]
      BY DEF IndAuto, TypeOK
    <2>6. v # Nil
      BY <2>1, NilType DEF Reshard
    <2>7. k \in owner[n_old]
      <3> SUFFICES ASSUME k \notin owner[n_old]
                   PROVE FALSE
        OBVIOUS
      <3>1. table[n_old][k] = Nil
        BY DEF IndAuto, StrConj_0
      <3>2. table[n_old][k] = v
        BY <2>1 DEF Reshard
      <3>3. FALSE
        BY <2>6, <3>1, <3>2
      <3>4. QED
        BY <3>3
    <2>8. \A msg \in transfer_msg : msg[2] # k
      BY <2>7 DEF IndAuto, StrConj_3
    <2>9. StrConj_0'
      <3> SUFFICES ASSUME NEW n \in Node,
                           NEW kk \in Key,
                           kk \notin owner'[n]
                   PROVE table'[n][kk] = Nil
        BY DEF StrConj_0
      <3>1. CASE n = n_old /\ kk = k
        <4>1. n = n_old
          BY <3>1
        <4>2. kk = k
          BY <3>1
        <4>3. table'[n_old][k] = Nil
          BY <2>1, <2>4, Z3 DEF Reshard
        <4>4. QED
          BY <4>1, <4>2, <4>3
      <3>2. CASE ~(n = n_old /\ kk = k)
        <4>1. kk \notin owner[n]
          <5>1. CASE n = n_old
            <6>1. kk # k
              BY <3>2, <5>1
            <6>2. owner'[n_old] = owner[n_old] \ {k}
              BY <2>1, <2>5, Z3 DEF Reshard
            <6>3. QED
              BY <5>1, <6>1, <6>2
          <5>2. CASE n # n_old
            <6>1. owner'[n] = owner[n]
              BY <2>1, <2>5, <5>2, Z3 DEF Reshard
            <6>2. QED
              BY <6>1
          <5>3. QED
            BY <5>1, <5>2
        <4>2. table[n][kk] = Nil
          BY <4>1 DEF IndAuto, StrConj_0
        <4>3. table'[n][kk] = table[n][kk]
          <5>1. CASE n = n_old
            <6>1. kk # k
              BY <3>2, <5>1
            <6>2. QED
              BY <2>1, <2>4, <5>1, <6>1, Z3 DEF Reshard
          <5>2. CASE n # n_old
            BY <2>1, <2>4, <5>2, Z3 DEF Reshard
          <5>3. QED
            BY <5>1, <5>2
        <4>4. QED
          BY <4>2, <4>3
      <3>3. QED
        BY <3>1, <3>2
    <2>10. StrConj_1'
      <3> SUFFICES ASSUME NEW kk \in Key,
                           NEW i \in Node,
                           NEW j \in Node,
                           kk \in owner'[i],
                           kk \in owner'[j]
                   PROVE i = j
        BY DEF StrConj_1
      <3>1. kk \in owner[i]
        <4>1. CASE i = n_old
          <5>1. owner'[n_old] = owner[n_old] \ {k}
            BY <2>1, <2>5, Z3 DEF Reshard
          <5>2. QED
            BY <4>1, <5>1
        <4>2. CASE i # n_old
          <5>1. owner'[i] = owner[i]
            BY <2>1, <2>5, <4>2, Z3 DEF Reshard
          <5>2. QED
            BY <5>1
        <4>3. QED
          BY <4>1, <4>2
      <3>2. kk \in owner[j]
        <4>1. CASE j = n_old
          <5>1. owner'[n_old] = owner[n_old] \ {k}
            BY <2>1, <2>5, Z3 DEF Reshard
          <5>2. QED
            BY <4>1, <5>1
        <4>2. CASE j # n_old
          <5>1. owner'[j] = owner[j]
            BY <2>1, <2>5, <4>2, Z3 DEF Reshard
          <5>2. QED
            BY <5>1
        <4>3. QED
          BY <4>1, <4>2
      <3>3. QED
        BY <3>1, <3>2 DEF IndAuto, StrConj_1
    <2>11. StrConj_2'
      <3> SUFFICES ASSUME NEW kk \in Key,
                           NEW m1 \in transfer_msg',
                           NEW m2 \in transfer_msg',
                           m1[2] = kk,
                           m2[2] = kk
                   PROVE m1 = m2
        BY DEF StrConj_2
      <3>1. CASE m1 \in transfer_msg /\ m2 \in transfer_msg
        BY <3>1 DEF IndAuto, StrConj_2
      <3>2. CASE m1 \notin transfer_msg
        <4>1. m1 = <<n_new, k, v>>
          BY <2>1, <3>2, Z3 DEF Reshard
        <4>2. kk = k
          BY <4>1
        <4>3. m2 \notin transfer_msg
          <5> SUFFICES ASSUME m2 \in transfer_msg
                       PROVE FALSE
            OBVIOUS
          <5>1. m2[2] # k
            BY <2>8
          <5>2. FALSE
            BY <4>2, <5>1
          <5>3. QED
            BY <5>2
        <4>4. m2 = <<n_new, k, v>>
          BY <2>1, <4>3, Z3 DEF Reshard
        <4>5. QED
          BY <4>1, <4>4
      <3>3. CASE m2 \notin transfer_msg
        <4>1. m2 = <<n_new, k, v>>
          BY <2>1, <3>3, Z3 DEF Reshard
        <4>2. kk = k
          BY <4>1
        <4>3. m1 \notin transfer_msg
          <5> SUFFICES ASSUME m1 \in transfer_msg
                       PROVE FALSE
            OBVIOUS
          <5>1. m1[2] # k
            BY <2>8
          <5>2. FALSE
            BY <4>2, <5>1
          <5>3. QED
            BY <5>2
        <4>4. m1 = <<n_new, k, v>>
          BY <2>1, <4>3, Z3 DEF Reshard
        <4>5. QED
          BY <4>1, <4>4
      <3>4. QED
        BY <3>1, <3>2, <3>3
    <2>12. StrConj_3'
      <3> SUFFICES ASSUME NEW kk \in Key,
                           NEW n \in Node,
                           kk \in owner'[n]
                   PROVE \A msg \in transfer_msg' : msg[2] # kk
        BY DEF StrConj_3
      <3>1. kk \in owner[n]
        <4>1. CASE n = n_old
          <5>1. owner'[n_old] = owner[n_old] \ {k}
            BY <2>1, <2>5, Z3 DEF Reshard
          <5>2. QED
            BY <4>1, <5>1
        <4>2. CASE n # n_old
          <5>1. owner'[n] = owner[n]
            BY <2>1, <2>5, <4>2, Z3 DEF Reshard
          <5>2. QED
            BY <5>1
        <4>3. QED
          BY <4>1, <4>2
      <3>2. CASE kk = k
        <4>1. n = n_old
          BY <2>7, <3>1, <3>2 DEF IndAuto, StrConj_1
        <4>2. k \notin owner'[n_old]
          <5>1. owner'[n_old] = owner[n_old] \ {k}
            BY <2>1, <2>5, Z3 DEF Reshard
          <5>2. QED
            BY <5>1
        <4>3. FALSE
          BY <3>2, <4>1, <4>2
        <4>4. QED
          BY <4>3
      <3>3. CASE kk # k
        <4>1. \A msg \in transfer_msg : msg[2] # kk
          BY <3>1 DEF IndAuto, StrConj_3
        <4>2. <<n_new, k, v>>[2] # kk
          BY <3>3
        <4>3. QED
          BY <2>1, <4>1, <4>2, Z3 DEF Reshard
      <3>4. QED
        BY <3>2, <3>3
    <2>13. StrConj_4'
      <3> SUFFICES ASSUME NEW kk \in Key
                   PROVE (\E n \in Node : kk \in owner'[n]) \/ (\E n \in Node, val \in Value : <<n, kk, val>> \in transfer_msg')
        BY DEF StrConj_4
      <3>1. CASE kk = k
        <4>1. <<n_new, k, v>> \in transfer_msg'
          BY <2>1 DEF Reshard
        <4>2. QED
          BY <3>1, <4>1
      <3>2. CASE kk # k
        <4>1. (\E n \in Node : kk \in owner[n]) \/ (\E n \in Node, val \in Value : <<n, kk, val>> \in transfer_msg)
          BY DEF IndAuto, StrConj_4
        <4>2. CASE \E n \in Node : kk \in owner[n]
          <5>1. PICK n0 \in Node : kk \in owner[n0]
            BY <4>2
          <5>2. kk \in owner'[n0]
            <6>1. CASE n0 = n_old
              <7>1. owner'[n_old] = owner[n_old] \ {k}
                BY <2>1, <2>5, Z3 DEF Reshard
              <7>2. QED
                BY <3>2, <5>1, <6>1, <7>1
            <6>2. CASE n0 # n_old
              <7>1. owner'[n0] = owner[n0]
                BY <2>1, <2>5, <6>2, Z3 DEF Reshard
              <7>2. QED
                BY <5>1, <7>1
            <6>3. QED
              BY <6>1, <6>2
          <5>3. QED
            BY <5>1, <5>2
        <4>3. CASE \E n \in Node, val \in Value : <<n, kk, val>> \in transfer_msg
          <5>1. PICK n0 \in Node, val0 \in Value : <<n0, kk, val0>> \in transfer_msg
            BY <4>3
          <5>2. <<n0, kk, val0>> \in transfer_msg'
            BY <2>1, <5>1 DEF Reshard
          <5>3. QED
            BY <5>1, <5>2
        <4>4. QED
          BY <4>1, <4>2, <4>3
      <3>3. QED
        BY <3>1, <3>2
    <2>14. QED
      BY <2>2, <2>3, <2>9, <2>10, <2>11, <2>12, <2>13 DEF IndAuto
  <1>2. CASE \E n \in Node, k \in Key, v \in Value : RecvTransferMsg(n, k, v)
    BY <1>2, Z3 DEF IndAuto, Next, TypeOK, Safety, RecvTransferMsg, StrConj_0, StrConj_1, StrConj_2, StrConj_3, StrConj_4
  <1>3. CASE \E n \in Node, k \in Key, v \in Value : Put(n, k, v)
    BY <1>3, Z3 DEF IndAuto, Next, TypeOK, Safety, Put, StrConj_0, StrConj_1, StrConj_2, StrConj_3, StrConj_4
  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF Next

====
