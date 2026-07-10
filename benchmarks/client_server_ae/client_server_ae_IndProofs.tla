---- MODULE client_server_ae_IndProofs ----
EXTENDS client_server_ae, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/client_server_ae.out
\* Proof uses TypeOK.

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ \A n \in Node, p \in Response : <<n,p>> \in response_sent => ResponseMatched(n,p)

ASSUME Fin == IsFiniteSet(Node) /\ IsFiniteSet(Request) /\ IsFiniteSet(Response)

THEOREM Init => IndAuto
  <1> SUFFICES ASSUME Init
               PROVE IndAuto
    OBVIOUS
  <1>1. TypeOK
    BY DEF Init, TypeOK
  <1>2. Safety
    BY DEF Init, Safety, ResponseMatched
  <1>3. \A n \in Node, p \in Response : <<n,p>> \in response_sent => ResponseMatched(n,p)
    BY DEF Init, ResponseMatched
  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF IndAuto

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E n \in Node, r \in Request : NewRequest(n, r)
    <2>1. PICK n \in Node, r \in Request : NewRequest(n, r)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, NewRequest
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, NewRequest, ResponseMatched
    <2>4. \A n0 \in Node, p0 \in Response : <<n0,p0>> \in response_sent' => ResponseMatched(n0,p0)'
      BY <2>1, Z3 DEF IndAuto, NewRequest, ResponseMatched
    <2>5. QED
      BY <2>2, <2>3, <2>4 DEF IndAuto

  <1>2. CASE \E n \in Node, r \in Request, p \in Response : Respond(n, r, p)
    <2>1. PICK n \in Node, r \in Request, p \in Response : Respond(n, r, p)
      BY <1>2
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Respond
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, Respond, ResponseMatched
    <2>4. \A n0 \in Node, p0 \in Response : <<n0,p0>> \in response_sent' => ResponseMatched(n0,p0)'
      BY <2>1, Z3 DEF IndAuto, Respond, ResponseMatched
    <2>5. QED
      BY <2>2, <2>3, <2>4 DEF IndAuto

  <1>3. CASE \E n \in Node, p \in Response : ReceiveResponse(n, p)
    <2>1. PICK n \in Node, p \in Response : ReceiveResponse(n, p)
      BY <1>3
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, ReceiveResponse
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, ReceiveResponse, ResponseMatched
    <2>4. \A n0 \in Node, p0 \in Response : <<n0,p0>> \in response_sent' => ResponseMatched(n0,p0)'
      BY <2>1, Z3 DEF IndAuto, ReceiveResponse, ResponseMatched
    <2>5. QED
      BY <2>2, <2>3, <2>4 DEF IndAuto

  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF Next

====
