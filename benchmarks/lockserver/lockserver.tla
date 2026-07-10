---- MODULE lockserver ----

EXTENDS TLC, Naturals

CONSTANT
    \* @type: Set(Str);
    Server,
    \* @type: Set(Str);
    Client

CONSTANT
    \* @type: Str;
    Nil

VARIABLE
    \* @type: Str -> Bool;
    semaphore,
    \* @type: Str -> Set(Str);
    clientlocks

vars == <<semaphore, clientlocks>>

Connect(c, s) == 
    /\ semaphore[s] = TRUE
    /\ clientlocks' = [clientlocks EXCEPT ![c] = clientlocks[c] \cup {s}]
    /\ semaphore' = [semaphore EXCEPT ![s] = FALSE]

Disconnect(c, s) ==
    /\ s \in clientlocks[c]
    /\ clientlocks' = [clientlocks EXCEPT ![c] = clientlocks[c] \ {s}]
    /\ semaphore' = [semaphore EXCEPT ![s] = TRUE]
    
Init == 
    /\ semaphore = [i \in Server |-> TRUE]
    /\ clientlocks = [i \in Client |-> {}]

Next == 
    \/ \E c \in Client, s \in Server : Connect(c, s)
    \/ \E c \in Client, s \in Server : Disconnect(c, s)

NextUnchanged == UNCHANGED vars

TypeOK == 
    /\ semaphore \in [Server -> BOOLEAN]
    /\ clientlocks \in [Client -> SUBSET Server]

Safety == \A ci,cj \in Client : (clientlocks[ci] \cap clientlocks[cj] # {}) => (ci = cj)

====
