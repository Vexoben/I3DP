---- MODULE client_server_db_ae_IndProofs ----
EXTENDS client_server_db_ae, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/client_server_db_ae.out
\* Proof uses TypeOK.
\* 4 strengthening clauses verified inductive by Apalache on 4-node model.

StrConj_0 ==
  \A i \in DbRequestId, j \in Node, k \in Node :
      (<<i,j>> \in t /\ <<i,k>> \in t) => j = k

StrConj_1 ==
  \A i \in DbRequestId, r \in Request :
      <<i,r>> \in db_request_sent =>
        \E n \in Node : <<n,r>> \in request_sent /\ <<i,n>> \in t

StrConj_2 ==
  \A n \in Node, p \in Response :
      <<n,p>> \in response_sent =>
        \E i \in DbRequestId : <<i,p>> \in db_response_sent /\ <<i,n>> \in t

StrConj_3 ==
  \A i \in DbRequestId, p \in Response :
      <<i,p>> \in db_response_sent =>
        \E r \in Request : <<i,r>> \in db_request_sent /\ <<r,p>> \in match

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2
  /\ StrConj_3

\* ---------------------------------------------------------------------------
\* Initiation proofs
\* ---------------------------------------------------------------------------

THEOREM Init_Implies_TypeOK ==
Init => TypeOK
PROOF
  BY DEF Init, TypeOK

THEOREM Init_Implies_Safety ==
Init => Safety
PROOF
  BY DEF ResponseMatched, Init, Safety

THEOREM Init_Implies_StrConj_0 ==
Init => StrConj_0
PROOF
  BY DEF Init, StrConj_0

THEOREM Init_Implies_StrConj_1 ==
Init => StrConj_1
PROOF
  BY DEF Init, StrConj_1

THEOREM Init_Implies_StrConj_2 ==
Init => StrConj_2
PROOF
  BY DEF Init, StrConj_2

THEOREM Init_Implies_StrConj_3 ==
Init => StrConj_3
PROOF
  BY DEF Init, StrConj_3

THEOREM Init_Implies_IndAuto ==
Init => IndAuto
BY Init_Implies_TypeOK, Init_Implies_Safety, Init_Implies_StrConj_0, Init_Implies_StrConj_1, Init_Implies_StrConj_2, Init_Implies_StrConj_3 DEF IndAuto

\* ---------------------------------------------------------------------------
\* Action 1: NewRequest
\* ---------------------------------------------------------------------------

THEOREM A1_Preserves_TypeOK_match ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE match' \in SUBSET (Request \X Response)
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_TypeOK_request_sent ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE request_sent' \in SUBSET (Node \X Request)
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_TypeOK_response_sent ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE response_sent' \in SUBSET (Node \X Response)
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_TypeOK_response_received ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE response_received' \in SUBSET (Node \X Response)
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_TypeOK_db_request_sent ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE db_request_sent' \in SUBSET (DbRequestId \X Request)
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_TypeOK_db_response_sent ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE db_response_sent' \in SUBSET (DbRequestId \X Response)
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_TypeOK_t ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE t' \in SUBSET (DbRequestId \X Node)
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_TypeOK ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE TypeOK'
BY A1_Preserves_TypeOK_match, A1_Preserves_TypeOK_request_sent, A1_Preserves_TypeOK_response_sent, A1_Preserves_TypeOK_response_received, A1_Preserves_TypeOK_db_request_sent, A1_Preserves_TypeOK_db_response_sent, A1_Preserves_TypeOK_t DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_Safety ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE Safety'
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_StrConj_0 ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE StrConj_0'
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_StrConj_1 ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE StrConj_1'
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_StrConj_2 ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE StrConj_2'
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_StrConj_3 ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE StrConj_3'
PROOF
  BY DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Params_Preserves_IndAuto ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NewRequest(n,r)
PROVE IndAuto'
BY A1_Preserves_TypeOK, A1_Preserves_Safety, A1_Preserves_StrConj_0, A1_Preserves_StrConj_1, A1_Preserves_StrConj_2, A1_Preserves_StrConj_3 DEF ResponseMatched, NewRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A1_Preserves_IndAuto ==
ASSUME IndAuto, \E n \in Node, r \in Request : NewRequest(n,r)
PROVE IndAuto'
PROOF
  <1>1. PICK n \in Node, r \in Request : NewRequest(n,r)
    OBVIOUS
  <1>2. QED
    BY <1>1, A1_Params_Preserves_IndAuto

\* ---------------------------------------------------------------------------
\* Action 2: ServerProcessRequest
\* ---------------------------------------------------------------------------

THEOREM A2_Preserves_TypeOK_match ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE match' \in SUBSET (Request \X Response)
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_TypeOK_request_sent ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE request_sent' \in SUBSET (Node \X Request)
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_TypeOK_response_sent ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE response_sent' \in SUBSET (Node \X Response)
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_TypeOK_response_received ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE response_received' \in SUBSET (Node \X Response)
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_TypeOK_db_request_sent ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE db_request_sent' \in SUBSET (DbRequestId \X Request)
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_TypeOK_db_response_sent ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE db_response_sent' \in SUBSET (DbRequestId \X Response)
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_TypeOK_t ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE t' \in SUBSET (DbRequestId \X Node)
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_TypeOK ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE TypeOK'
BY A2_Preserves_TypeOK_match, A2_Preserves_TypeOK_request_sent, A2_Preserves_TypeOK_response_sent, A2_Preserves_TypeOK_response_received, A2_Preserves_TypeOK_db_request_sent, A2_Preserves_TypeOK_db_response_sent, A2_Preserves_TypeOK_t DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_Safety ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE Safety'
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_StrConj_0 ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE StrConj_0'
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_StrConj_1 ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE StrConj_1'
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_StrConj_2 ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE StrConj_2'
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_StrConj_3 ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE StrConj_3'
PROOF
  BY DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Params_Preserves_IndAuto ==
ASSUME IndAuto, NEW n \in Node, NEW r \in Request, NEW i \in DbRequestId, ServerProcessRequest(n,r,i)
PROVE IndAuto'
BY A2_Preserves_TypeOK, A2_Preserves_Safety, A2_Preserves_StrConj_0, A2_Preserves_StrConj_1, A2_Preserves_StrConj_2, A2_Preserves_StrConj_3 DEF NoneWithId, ResponseMatched, ServerProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A2_Preserves_IndAuto ==
ASSUME IndAuto, \E n \in Node, r \in Request, i \in DbRequestId : ServerProcessRequest(n,r,i)
PROVE IndAuto'
PROOF
  <1>1. PICK n \in Node, r \in Request, i \in DbRequestId : ServerProcessRequest(n,r,i)
    OBVIOUS
  <1>2. QED
    BY <1>1, A2_Params_Preserves_IndAuto

\* ---------------------------------------------------------------------------
\* Action 3: DbProcessRequest
\* ---------------------------------------------------------------------------

THEOREM A3_Preserves_TypeOK_match ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE match' \in SUBSET (Request \X Response)
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_TypeOK_request_sent ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE request_sent' \in SUBSET (Node \X Request)
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_TypeOK_response_sent ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE response_sent' \in SUBSET (Node \X Response)
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_TypeOK_response_received ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE response_received' \in SUBSET (Node \X Response)
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_TypeOK_db_request_sent ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE db_request_sent' \in SUBSET (DbRequestId \X Request)
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_TypeOK_db_response_sent ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE db_response_sent' \in SUBSET (DbRequestId \X Response)
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_TypeOK_t ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE t' \in SUBSET (DbRequestId \X Node)
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_TypeOK ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE TypeOK'
BY A3_Preserves_TypeOK_match, A3_Preserves_TypeOK_request_sent, A3_Preserves_TypeOK_response_sent, A3_Preserves_TypeOK_response_received, A3_Preserves_TypeOK_db_request_sent, A3_Preserves_TypeOK_db_response_sent, A3_Preserves_TypeOK_t DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_Safety ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE Safety'
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_StrConj_0 ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE StrConj_0'
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_StrConj_1 ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE StrConj_1'
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_StrConj_2 ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE StrConj_2'
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_StrConj_3 ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE StrConj_3'
PROOF
  BY DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Params_Preserves_IndAuto ==
ASSUME IndAuto, NEW r \in Request, NEW i \in DbRequestId, NEW p \in Response, DbProcessRequest(i,r,p)
PROVE IndAuto'
BY A3_Preserves_TypeOK, A3_Preserves_Safety, A3_Preserves_StrConj_0, A3_Preserves_StrConj_1, A3_Preserves_StrConj_2, A3_Preserves_StrConj_3 DEF ResponseMatched, DbProcessRequest, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A3_Preserves_IndAuto ==
ASSUME IndAuto, \E r \in Request, i \in DbRequestId, p \in Response : DbProcessRequest(i,r,p)
PROVE IndAuto'
PROOF
  <1>1. PICK r \in Request, i \in DbRequestId, p \in Response : DbProcessRequest(i,r,p)
    OBVIOUS
  <1>2. QED
    BY <1>1, A3_Params_Preserves_IndAuto

\* ---------------------------------------------------------------------------
\* Action 4: ServerProcessDbResponse
\* ---------------------------------------------------------------------------

THEOREM A4_Preserves_TypeOK_match ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE match' \in SUBSET (Request \X Response)
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_TypeOK_request_sent ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE request_sent' \in SUBSET (Node \X Request)
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_TypeOK_response_sent ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE response_sent' \in SUBSET (Node \X Response)
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_TypeOK_response_received ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE response_received' \in SUBSET (Node \X Response)
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_TypeOK_db_request_sent ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE db_request_sent' \in SUBSET (DbRequestId \X Request)
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_TypeOK_db_response_sent ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE db_response_sent' \in SUBSET (DbRequestId \X Response)
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_TypeOK_t ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE t' \in SUBSET (DbRequestId \X Node)
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_TypeOK ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE TypeOK'
BY A4_Preserves_TypeOK_match, A4_Preserves_TypeOK_request_sent, A4_Preserves_TypeOK_response_sent, A4_Preserves_TypeOK_response_received, A4_Preserves_TypeOK_db_request_sent, A4_Preserves_TypeOK_db_response_sent, A4_Preserves_TypeOK_t DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_Safety ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE Safety'
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_StrConj_0 ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE StrConj_0'
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_StrConj_1 ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE StrConj_1'
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_StrConj_2 ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE StrConj_2'
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_StrConj_3 ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE StrConj_3'
PROOF
  BY DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Params_Preserves_IndAuto ==
ASSUME IndAuto, NEW n \in Node, NEW i \in DbRequestId, NEW p \in Response, ServerProcessDbResponse(n,i,p)
PROVE IndAuto'
BY A4_Preserves_TypeOK, A4_Preserves_Safety, A4_Preserves_StrConj_0, A4_Preserves_StrConj_1, A4_Preserves_StrConj_2, A4_Preserves_StrConj_3 DEF ResponseMatched, ServerProcessDbResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A4_Preserves_IndAuto ==
ASSUME IndAuto, \E n \in Node, i \in DbRequestId, p \in Response : ServerProcessDbResponse(n,i,p)
PROVE IndAuto'
PROOF
  <1>1. PICK n \in Node, i \in DbRequestId, p \in Response : ServerProcessDbResponse(n,i,p)
    OBVIOUS
  <1>2. QED
    BY <1>1, A4_Params_Preserves_IndAuto

\* ---------------------------------------------------------------------------
\* Action 5: ReceiveResponse
\* ---------------------------------------------------------------------------

THEOREM A5_Preserves_TypeOK_match ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE match' \in SUBSET (Request \X Response)
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_TypeOK_request_sent ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE request_sent' \in SUBSET (Node \X Request)
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_TypeOK_response_sent ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE response_sent' \in SUBSET (Node \X Response)
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_TypeOK_response_received ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE response_received' \in SUBSET (Node \X Response)
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_TypeOK_db_request_sent ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE db_request_sent' \in SUBSET (DbRequestId \X Request)
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_TypeOK_db_response_sent ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE db_response_sent' \in SUBSET (DbRequestId \X Response)
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_TypeOK_t ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE t' \in SUBSET (DbRequestId \X Node)
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_TypeOK ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE TypeOK'
BY A5_Preserves_TypeOK_match, A5_Preserves_TypeOK_request_sent, A5_Preserves_TypeOK_response_sent, A5_Preserves_TypeOK_response_received, A5_Preserves_TypeOK_db_request_sent, A5_Preserves_TypeOK_db_response_sent, A5_Preserves_TypeOK_t DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_Safety ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE Safety'
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_StrConj_0 ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE StrConj_0'
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_StrConj_1 ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE StrConj_1'
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_StrConj_2 ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE StrConj_2'
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_StrConj_3 ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE StrConj_3'
PROOF
  BY DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Params_Preserves_IndAuto ==
ASSUME IndAuto, NEW n \in Node, NEW p \in Response, ReceiveResponse(n,p)
PROVE IndAuto'
BY A5_Preserves_TypeOK, A5_Preserves_Safety, A5_Preserves_StrConj_0, A5_Preserves_StrConj_1, A5_Preserves_StrConj_2, A5_Preserves_StrConj_3 DEF ResponseMatched, ReceiveResponse, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

THEOREM A5_Preserves_IndAuto ==
ASSUME IndAuto, \E n \in Node, p \in Response : ReceiveResponse(n,p)
PROVE IndAuto'
PROOF
  <1>1. PICK n \in Node, p \in Response : ReceiveResponse(n,p)
    OBVIOUS
  <1>2. QED
    BY <1>1, A5_Params_Preserves_IndAuto

THEOREM Next_Preserves_IndAuto ==
IndAuto /\ Next => IndAuto'
BY A1_Preserves_IndAuto, A2_Preserves_IndAuto, A3_Preserves_IndAuto, A4_Preserves_IndAuto, A5_Preserves_IndAuto DEF NoneWithId, ResponseMatched, NewRequest, ServerProcessRequest, DbProcessRequest, ServerProcessDbResponse, ReceiveResponse, Next, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2, StrConj_3, IndAuto

====