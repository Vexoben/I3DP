---- MODULE client_server_db_ae ----

EXTENDS Naturals, TLC, Randomization, FiniteSets

CONSTANT
    \* @type: Set(Str);
    Node,
    \* @type: Set(Str);
    Request,
    \* @type: Set(Str);
    Response,
    \* @type: Set(Str);
    DbRequestId,
    \* @type: Int;
    MaxMatchSize,
    \* @type: Int;
    MaxRequestsSent,
    \* @type: Int;
    MaxResponsesSent,
    \* @type: Int;
    MaxResponsesReceived,
    \* @type: Int;
    MaxDbRequestsSent,
    \* @type: Int;
    MaxDbResponsesSent,
    \* @type: Int;
    MaxTrackedIds

VARIABLE
    \* @type: Set(<<Str, Str>>);
    match,
    \* @type: Set(<<Str, Str>>);
    request_sent,
    \* @type: Set(<<Str, Str>>);
    response_sent,
    \* @type: Set(<<Str, Str>>);
    response_received,
    \* @type: Set(<<Str, Str>>);
    db_request_sent,
    \* @type: Set(<<Str, Str>>);
    db_response_sent,
    \* @type: Set(<<Str, Str>>);
    t

\* @type: <<Set(<<Str, Str>>), Set(<<Str, Str>>), Set(<<Str, Str>>), Set(<<Str, Str>>), Set(<<Str, Str>>), Set(<<Str, Str>>), Set(<<Str, Str>>)>>;
vars == <<match,request_sent,response_sent,response_received,db_request_sent,db_response_sent,t>>

NoneWithId(i) == \A n \in Node : <<i,n>> \notin t
ResponseMatched(n,p) == \E r \in Request : (<<n,r>> \in request_sent) /\ <<r,p>> \in match

NewRequest(n, r) ==
    /\ request_sent' = request_sent \cup {<<n,r>>}
    /\ UNCHANGED <<match,response_sent,response_received,db_request_sent,db_response_sent,t>>

ServerProcessRequest(n,r,i) ==
    /\ <<n,r>> \in request_sent
    /\ NoneWithId(i)
    /\ t' = t \cup {<<i,n>>}
    /\ db_request_sent' = db_request_sent \cup {<<i,r>>}
    /\ UNCHANGED <<match,request_sent,response_sent,response_received,db_response_sent>>

DbProcessRequest(i,r,p) ==
    /\ <<i,r>> \in db_request_sent
    /\ <<r,p>> \in match
    /\ db_response_sent' = db_response_sent \cup {<<i,p>>}
    /\ UNCHANGED <<match,request_sent,response_sent,response_received,db_request_sent,t>>

ServerProcessDbResponse(n,i,p) ==
    /\ <<i,p>> \in db_response_sent
    /\ <<i,n>> \in t
    /\ response_sent' = response_sent \cup {<<n,p>>}
    /\ UNCHANGED <<match,request_sent,response_received,db_request_sent,db_response_sent,t>>

ReceiveResponse(n,p) == 
    /\ <<n,p>> \in response_sent
    /\ response_received' = response_received \cup {<<n,p>>}
    /\ UNCHANGED <<match,request_sent,response_sent,db_request_sent,db_response_sent,t>>

Next ==
    \/ \E n \in Node, r \in Request : NewRequest(n,r)
    \/ \E n \in Node, r \in Request, i \in DbRequestId : ServerProcessRequest(n,r,i)
    \/ \E r \in Request, i \in DbRequestId, p \in Response : DbProcessRequest(i,r,p)
    \/ \E n \in Node, i \in DbRequestId, p \in Response : ServerProcessDbResponse(n,i,p)
    \/ \E n \in Node, p \in Response : ReceiveResponse(n,p)

Init == 
    /\ match \in SUBSET (Request \X Response)
    /\ request_sent = {}
    /\ response_sent = {}
    /\ response_received = {}
    /\ db_request_sent = {}
    /\ db_response_sent = {}
    /\ t = {}

TypeOK ==
    /\ match \in SUBSET (Request \X Response)
    /\ request_sent \in SUBSET (Node \X Request)
    /\ response_sent \in SUBSET (Node \X Response)
    /\ response_received \in SUBSET (Node \X Response)
    /\ db_request_sent \in SUBSET (DbRequestId \X Request)
    /\ db_response_sent \in SUBSET (DbRequestId \X Response)
    /\ t \in SUBSET (DbRequestId \X Node)

TypeOKRandom ==
    /\ match \in RandomSubset(8, SUBSET (Request \X Response))
    /\ request_sent \in RandomSubset(6, SUBSET (Node \X Request))
    /\ response_sent \in RandomSubset(6, SUBSET (Node \X Response))
    /\ response_received \in RandomSubset(6, SUBSET (Node \X Response))
    /\ db_request_sent \in RandomSubset(6, SUBSET (DbRequestId \X Request))
    /\ db_response_sent \in RandomSetOfSubsets(6, 3, (DbRequestId \X Response))
    /\ t \in RandomSetOfSubsets(6, 3, (DbRequestId \X Node))

TypeOKRandomBoundedSmall ==
    /\ match \in RandomSetOfSubsets(6, 2, (Request \X Response))
    /\ request_sent \in RandomSetOfSubsets(6, 2, (Node \X Request))
    /\ response_sent \in RandomSetOfSubsets(6, 2, (Node \X Response))
    /\ response_received \in RandomSetOfSubsets(4, 1, (Node \X Response))
    /\ db_request_sent \in RandomSetOfSubsets(4, 1, (DbRequestId \X Request))
    /\ db_response_sent \in RandomSetOfSubsets(4, 1, (DbRequestId \X Response))
    /\ t \in RandomSetOfSubsets(4, 1, (DbRequestId \X Node))

StateConstraint ==
    /\ Cardinality(match) <= MaxMatchSize
    /\ Cardinality(request_sent) <= MaxRequestsSent
    /\ Cardinality(response_sent) <= MaxResponsesSent
    /\ Cardinality(response_received) <= MaxResponsesReceived
    /\ Cardinality(db_request_sent) <= MaxDbRequestsSent
    /\ Cardinality(db_response_sent) <= MaxDbResponsesSent
    /\ Cardinality(t) <= MaxTrackedIds
    /\ \A i \in DbRequestId, n1 \in Node, n2 \in Node :
        (<<i,n1>> \in t /\ <<i,n2>> \in t) => n1 = n2
    /\ \A i \in DbRequestId, r1 \in Request, r2 \in Request :
        (<<i,r1>> \in db_request_sent /\ <<i,r2>> \in db_request_sent) => r1 = r2

Safety == \A n \in Node, p \in Response : (<<n,p>> \in response_received) => ResponseMatched(n,p)

Symmetry == Permutations(Node) \cup Permutations(Request) \cup Permutations(Response) \cup Permutations(DbRequestId)

NextUnchanged == UNCHANGED vars

Test == response_received = {}

====
