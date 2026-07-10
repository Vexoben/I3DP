--------------------------- MODULE SimpleRegular ---------------------------

EXTENDS Integers

CONSTANT
    \* @type: Int;
    N
ASSUME NAssump ==  (N \in Nat) /\ (N > 0)

VARIABLE
    \* @type: Int -> Set(Int);
    x,
    \* @type: Int -> Int;
    y,
    \* @type: Int -> Str;
    pc

vars == << x, y, pc >>

ProcSet == (0..N-1)

Init == 
        /\ x = [i \in 0..(N-1) |-> {0}]
        /\ y = [i \in 0..(N-1) |-> 0]
        /\ pc = [self \in ProcSet |-> "a1"]

a1(self) == /\ pc[self] = "a1"
            /\ x' = [x EXCEPT ![self] = {0,1}]
            /\ pc' = [pc EXCEPT ![self] = "a2"]
            /\ y' = y

a2(self) == /\ pc[self] = "a2"
            /\ x' = [x EXCEPT ![self] = {1}]
            /\ pc' = [pc EXCEPT ![self] = "b"]
            /\ y' = y

b(self) == /\ pc[self] = "b"
           /\ \E v \in x[(self-1) % N]:
                y' = [y EXCEPT ![self] = v]
           /\ pc' = [pc EXCEPT ![self] = "Done"]
           /\ x' = x

proc(self) == a1(self) \/ a2(self) \/ b(self)

Next == \E self \in 0..N-1: proc(self)

Spec == Init /\ [][Next]_vars

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

NextUnchanged == UNCHANGED vars
-----------------------------------------------------------------------------

Safety == (\A i \in 0..(N-1) : pc[i] = "Done") => 
             (\E i \in 0..(N-1) : y[i] = 1)

TypeOK == /\ x \in [0..(N-1) -> {{0}, {1}, {0,1}}]
          /\ y \in [0..(N-1) -> {0,1}]
          /\ pc \in [0..(N-1) -> {"a1", "a2", "b", "Done"}]

======================================       
