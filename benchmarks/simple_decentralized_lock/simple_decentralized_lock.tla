---- MODULE simple_decentralized_lock ----

EXTENDS TLC

CONSTANT
    \* @type: Set(Str);
    Node

VARIABLE
    \* @type: Set(<<Str, Str>>);
    message,
    \* @type: Set(Str);
    has_lock

vars == <<message, has_lock>>

Send(src, dst) ==
    /\ src \in has_lock
    /\ message' = message \cup {<<src, dst>>}
    /\ has_lock' = has_lock \ {src}

Recv(src, dst) ==
    /\ <<src, dst>> \in message
    /\ message' = message \ {<<src,dst>>}
    /\ has_lock' = has_lock \cup {dst}

Next ==
    \/ \E src,dst \in Node : Send(src,dst)
    \/ \E src,dst \in Node : Recv(src,dst)

NextUnchanged == UNCHANGED vars

Init ==
    \E start \in Node :
        /\ message = {}
        /\ has_lock = {start}

TypeOK == 
    /\ message \in SUBSET (Node \X Node)
    /\ has_lock \in SUBSET Node

Safety == \A x,y \in Node : (x \in has_lock /\ y \in has_lock) => (x = y)

====
