---- MODULE learning_switch_i4 ----

EXTENDS TLC, Naturals, FiniteSets

CONSTANT
    \* @type: Set(Str);
    Packet,
    \* @type: Set(Str);
    Node

VARIABLE
    \* @type: Set(<<Str, Str, Str>>);
    pending,
    \* @type: Str -> Str;
    src,
    \* @type: Str -> Str;
    dst,
    \* @type: Set(<<Str, Str>>);
    link,
    \* @type: Set(<<Str, Str>>);
    route_dom,
    \* @type: Set(<<Str, Str, Str>>);
    route_tc

vars == <<pending,src,dst,link,route_dom,route_tc>>

\* @type: (Str) => Bool;
NewPacket(p) ==
    /\ pending' = pending \cup {<<p,src[p],src[p]>>}
    /\ UNCHANGED <<src,dst,link,route_dom,route_tc>>

\* @type: (Str, Str, Str) => Bool;
Flood(p,sw0,sw1) == 
    /\ <<p,sw0,sw1>> \in pending
    /\ <<dst[p],sw1>> \notin route_dom
    /\ LET cond1 == (<<src[p],sw1>> \notin route_dom) /\ (src[p] # sw1)
           cond2 == dst[p] # sw1 IN 
           /\ route_dom' = IF cond1 THEN route_dom \cup {<<src[p],sw1>>} ELSE route_dom
           /\ route_tc' = IF cond1 
                THEN ((route_tc \ ({src[p]} \X Node \X Node)) \cup
                               {<<pa,x,y>> \in ({src[p]} \X Node \X Node) : 
                                    (\/ <<pa,x,y>> \in route_tc 
                                     \/ (<<pa,x,sw1>> \in route_tc /\ <<pa,sw0,y>> \in route_tc))})
                ELSE route_tc
           /\ pending' = IF cond2 
                THEN ((pending \ ({p} \X {sw1} \X Node)) \cup
                            {<<pa,sw1a,y>> \in ({p} \X {sw1} \X Node) : <<sw1a,y>> \in link /\ y # sw0})
                ELSE pending
    /\ UNCHANGED <<src,dst,link>>
            
\* @type: (Str, Str, Str, Str) => Bool;
Route(p,sw0,sw1,sw2) ==
    /\ <<p,sw0,sw1>> \in pending
    /\ <<dst[p],sw1>> \in route_dom
    /\ <<dst[p],sw1,sw2>> \in route_tc 
    /\ sw1 # sw2
    /\ \A z \in Node : (<<dst[p],sw1,z>> \in route_tc /\ sw1 # z) => (<<dst[p],sw2,z>> \in route_tc)
    /\ LET cond1 == (<<src[p],sw1>> \notin route_dom) /\ (src[p] # sw1)
           cond2 == dst[p] # sw1 IN 
            /\ route_dom' = IF cond1 THEN route_dom \cup {<<src[p],sw1>>} ELSE route_dom
            /\ route_tc' = IF cond1 
                    THEN ((route_tc \ ({src[p]} \X Node \X Node)) \cup
                                   {<<pa,x,y>> \in ({src[p]} \X Node \X Node) : 
                                        (\/ <<pa,x,y>> \in route_tc 
                                         \/ (<<pa, x, sw1>> \in route_tc /\ <<pa, sw0, y>> \in route_tc))})
                    ELSE route_tc
            /\ pending' = IF cond2 THEN pending \cup {<<p,sw1,sw2>>} ELSE pending
    /\ UNCHANGED <<src,dst,link>>

Next ==
    \/ \E p \in Packet : NewPacket(p)
    \/ \E p \in Packet, sw0,sw1 \in Node : Flood(p,sw0,sw1)
    \/ \E p \in Packet, sw0,sw1,sw2 \in Node : Route(p,sw0,sw1,sw2)

Init ==
    /\ route_dom = {}
    /\ route_tc = {<<n,x,y>> \in Node \X Node \X Node : x = y}
    /\ pending = {}
    /\ src \in [Packet -> Node]
    /\ dst \in [Packet -> Node]
    /\ link \in SUBSET (Node \X Node)
    
    /\ \A x \in Node : <<x, x>> \notin link
    
    /\ \A x,y \in Node : (<<x, y>> \in link) => (<<y, x>> \in link)

Safety ==
    \A n,x,y,z \in Node : 
        /\ <<n,x,x>> \in route_tc
        /\ (<<n,x,y>> \in route_tc /\ <<n,y,z>> \in route_tc) => <<n,x,z>> \in route_tc
        /\ (<<n,x,y>> \in route_tc /\ <<n,y,x>> \in route_tc) => (x = y)
        /\ <<n,x,y>> \in route_tc /\ <<n,x,z>> \in route_tc => (<<n,y,z>> \in route_tc \/ <<n,z,y>> \in route_tc)

TypeOK ==
    /\ route_dom \in SUBSET (Node \X Node)
    /\ route_tc \in SUBSET (Node \X Node \X Node)
    /\ pending \in SUBSET (Packet \X Node \X Node)
    /\ src \in [Packet -> Node]
    /\ dst \in [Packet -> Node]
    /\ link \in SUBSET (Node \X Node)

LinkSymmetry ==
    \A x, y \in Node : (<<x, y>> \in link) => (<<y, x>> \in link)

\* Apalache traces render functions as SetAsFun({<<k, v>>, ...}).

SetAsFun(pairs) ==
    [p \in Packet |->
        LET typedPairs == pairs \cap (Packet \X Node) IN
            (CHOOSE pair \in typedPairs : pair[1] = p)[2]]

CurrentI3dpInvariant ==
    /\ Safety
    /\ \A n, x \in Node : (<<n, x>> \in route_dom) => (<<n, x>> \in link \/ <<x, n>> \in link)
    /\ \A n, x, y \in Node : (<<n, x, y>> \in route_tc /\ x # y) =>
        (<<n, x>> \in route_dom \/ <<n, y>> \in route_dom)
    /\ \A p \in Packet, x, y \in Node : (<<p, x, y>> \in pending) =>
        (<<src[p], x>> \in route_dom \/ x = src[p] \/ y = src[p])

Symmetry == Permutations(Node)

NextUnchanged == UNCHANGED vars

====
