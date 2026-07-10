---- MODULE lockserv_IndProofs ----
EXTENDS lockserv, TLAPS

\* I3DP result source:
\* outputs/benchmarks/lockserv.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A x \in Node : unlock_msg[x] => ~holds_lock[x]

StrConj_1 ==
  \A x \in Node : ~(grant_msg[x] /\ unlock_msg[x])

StrConj_2 ==
  \A x, y \in Node : (grant_msg[x] /\ grant_msg[y]) => (x = y)

StrConj_3 ==
  \A x, y \in Node : (unlock_msg[x] /\ grant_msg[y]) => (x = y)

StrConj_4 ==
  \A x, y \in Node : (unlock_msg[x] /\ holds_lock[y]) => (x = y)

StrConj_5 ==
  \A x, y \in Node : (unlock_msg[x] /\ unlock_msg[y]) => (x = y)

StrConj_6 ==
  \A x \in Node : grant_msg[x] => (~server_holds_lock /\ \A y \in Node : ~holds_lock[y])

StrConj_7 ==
  server_holds_lock => \A x \in Node : ~grant_msg[x] /\ ~holds_lock[x] /\ ~unlock_msg[x]

StrConj_8 ==
  TRUE

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2
  /\ StrConj_3
  /\ StrConj_4
  /\ StrConj_5
  /\ StrConj_6
  /\ StrConj_7

THEOREM Init => IndAuto
  BY DEF Init, IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2,
    StrConj_3, StrConj_4, StrConj_5, StrConj_6, StrConj_7

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E n \in Node : SendLock(n)
    <2>1. PICK n \in Node : SendLock(n)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, SendLock
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, SendLock
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, SendLock
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, SendLock
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, SendLock
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, SendLock
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, SendLock
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, SendLock
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, SendLock
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, SendLock
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>2. CASE \E n \in Node : RecvLock(n)
    <2>1. PICK n \in Node : RecvLock(n)
      BY <1>2
    <2>1a. DOMAIN grant_msg = Node
      BY DEF IndAuto, TypeOK
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, RecvLock
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, RecvLock
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, RecvLock
    <2>5. StrConj_1'
      <3>1. \A x \in Node : ~grant_msg[x] /\ ~holds_lock[x] /\ ~unlock_msg[x]
        <4> SUFFICES ASSUME NEW x \in Node
                     PROVE ~grant_msg[x] /\ ~holds_lock[x] /\ ~unlock_msg[x]
          OBVIOUS
        <4>1. server_holds_lock
          BY <2>1 DEF RecvLock
        <4>2. QED
          BY <4>1 DEF IndAuto, StrConj_7
      <3>2. QED
        BY <3>1, <2>1, Z3 DEF StrConj_1, RecvLock
    <2>6. StrConj_2'
      <3> SUFFICES ASSUME NEW x \in Node,
                         NEW y \in Node,
                         grant_msg'[x],
                         grant_msg'[y]
                   PROVE x = y
        BY DEF StrConj_2
      <3>1. CASE x = n
        <4>1. CASE y = n
          BY <3>1, <4>1
        <4>2. CASE y # n
          <5>1. grant_msg'[y] = grant_msg[y]
            BY <2>1, <2>1a, <4>2 DEF RecvLock, Z3
          <5>2. grant_msg[y]
            BY <5>1, Z3
          <5>3. server_holds_lock
            BY <2>1 DEF RecvLock
          <5>4. ~grant_msg[y] /\ ~holds_lock[y] /\ ~unlock_msg[y]
            BY <5>3 DEF IndAuto, StrConj_7
          <5>5. FALSE
            BY <5>2, <5>4
          <5>6. QED
            BY <5>5
        <4>3. QED
          BY <4>1, <4>2
      <3>2. CASE x # n
        <4>1. grant_msg'[x] = grant_msg[x]
          BY <2>1, <2>1a, <3>2 DEF RecvLock, Z3
        <4>2. grant_msg[x]
          BY <4>1, Z3
        <4>3. server_holds_lock
          BY <2>1 DEF RecvLock
        <4>4. ~grant_msg[x] /\ ~holds_lock[x] /\ ~unlock_msg[x]
          BY <4>3 DEF IndAuto, StrConj_7
        <4>5. FALSE
          BY <4>2, <4>4
        <4>6. QED
          BY <4>5
      <3>3. QED
        BY <3>1, <3>2
    <2>7. StrConj_3'
      <3>1. \A x \in Node : ~unlock_msg[x]
        <4> SUFFICES ASSUME NEW x \in Node
                     PROVE ~unlock_msg[x]
          OBVIOUS
        <4>1. server_holds_lock
          BY <2>1 DEF RecvLock
        <4>2. ~grant_msg[x] /\ ~holds_lock[x] /\ ~unlock_msg[x]
          BY <4>1 DEF IndAuto, StrConj_7
        <4>3. QED
          BY <4>2
      <3>2. QED
        BY <3>1, <2>1, Z3 DEF StrConj_3, RecvLock
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, RecvLock
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, RecvLock
    <2>10. StrConj_6'
      <3>1. \A x \in Node : ~holds_lock[x]
        <4> SUFFICES ASSUME NEW x \in Node
                     PROVE ~holds_lock[x]
          OBVIOUS
        <4>1. server_holds_lock
          BY <2>1 DEF RecvLock
        <4>2. ~grant_msg[x] /\ ~holds_lock[x] /\ ~unlock_msg[x]
          BY <4>1 DEF IndAuto, StrConj_7
        <4>3. QED
          BY <4>2
      <3>2. QED
        BY <3>1, <2>1, Z3 DEF StrConj_6, RecvLock
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, RecvLock
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>3. CASE \E n \in Node : RecvGrant(n)
    <2>1. PICK n \in Node : RecvGrant(n)
      BY <1>3
    <2>1a. DOMAIN holds_lock = Node
      BY DEF IndAuto, TypeOK
    <2>1b. DOMAIN unlock_msg = Node
      BY DEF IndAuto, TypeOK
    <2>1c. DOMAIN grant_msg = Node
      BY DEF IndAuto, TypeOK
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, RecvGrant
    <2>3. Safety'
      <3> SUFFICES ASSUME NEW x \in Node,
                         NEW y \in Node,
                         holds_lock'[x],
                         holds_lock'[y]
                   PROVE x = y
        BY DEF Safety
      <3>1. grant_msg[n]
        BY <2>1 DEF RecvGrant
      <3>2. \A z \in Node : ~holds_lock[z]
        <4> SUFFICES ASSUME NEW z \in Node
                     PROVE ~holds_lock[z]
          OBVIOUS
        <4>1. ~server_holds_lock /\ (\A y \in Node : ~holds_lock[y])
          BY <3>1 DEF IndAuto, StrConj_6
        <4>2. QED
          BY <4>1
      <3>3. holds_lock'[x] = (IF x = n THEN TRUE ELSE holds_lock[x])
        BY <2>1, <2>1a DEF RecvGrant, Z3
      <3>4. holds_lock'[y] = (IF y = n THEN TRUE ELSE holds_lock[y])
        BY <2>1, <2>1a DEF RecvGrant, Z3
      <3>5. x = n
        <4>1. CASE x = n
          BY <4>1
        <4>2. CASE x # n
          <5>1. holds_lock[x]
            BY <3>3, <4>2, Z3
          <5>2. FALSE
            BY <3>2, <5>1
          <5>3. QED
            BY <5>2
        <4>3. QED
          BY <4>1, <4>2
      <3>6. y = n
        <4>1. CASE y = n
          BY <4>1
        <4>2. CASE y # n
          <5>1. holds_lock[y]
            BY <3>4, <4>2, Z3
          <5>2. FALSE
            BY <3>2, <5>1
          <5>3. QED
            BY <5>2
        <4>3. QED
          BY <4>1, <4>2
      <3>7. QED
        BY <3>5, <3>6
    <2>4. StrConj_0'
      <3> SUFFICES ASSUME NEW x \in Node,
                         unlock_msg'[x]
                   PROVE ~holds_lock'[x]
        BY DEF StrConj_0
      <3>1. grant_msg[n]
        BY <2>1 DEF RecvGrant
      <3>2. ~server_holds_lock /\ (\A y \in Node : ~holds_lock[y])
        BY <3>1 DEF IndAuto, StrConj_6
      <3>3. unlock_msg[x] => x = n
        BY <3>1 DEF IndAuto, StrConj_3
      <3>4. ~(grant_msg[n] /\ unlock_msg[n])
        BY DEF IndAuto, StrConj_1
      <3>5. CASE x = n
        <4>1. holds_lock'[n] = TRUE
          BY <2>1, <2>1a DEF RecvGrant, Z3
        <4>2. unlock_msg'[n] = unlock_msg[n]
          BY <2>1, <2>1b DEF RecvGrant, Z3
        <4>3. unlock_msg[n]
          BY <3>5, <4>2, Z3
        <4>4. FALSE
          BY <3>1, <3>4, <4>3
        <4>5. QED
          BY <4>4
      <3>6. CASE x # n
        <4>1. unlock_msg'[x] = unlock_msg[x]
          BY <2>1, <2>1b, <3>6 DEF RecvGrant, Z3
        <4>2. unlock_msg[x]
          BY <4>1, Z3
        <4>3. x = n
          BY <3>3, <4>2
        <4>4. FALSE
          BY <3>6, <4>3
        <4>5. QED
          BY <4>4
      <3>7. QED
        BY <3>5, <3>6
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, RecvGrant
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, RecvGrant
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, RecvGrant
    <2>8. StrConj_4'
      <3> SUFFICES ASSUME NEW x \in Node,
                         NEW y \in Node,
                         unlock_msg'[x],
                         holds_lock'[y]
                   PROVE x = y
        BY DEF StrConj_4
      <3>1. grant_msg[n]
        BY <2>1 DEF RecvGrant
      <3>2. ~server_holds_lock /\ (\A z \in Node : ~holds_lock[z])
        BY <3>1 DEF IndAuto, StrConj_6
      <3>3. unlock_msg[x] => x = n
        BY <3>1 DEF IndAuto, StrConj_3
      <3>4. x = n
        <4>1. CASE x = n
          BY <4>1
        <4>2. CASE x # n
          <5>1. unlock_msg'[x] = unlock_msg[x]
            BY <2>1, <2>1b, <4>2 DEF RecvGrant, Z3
          <5>2. unlock_msg[x]
            BY <5>1, Z3
          <5>3. x = n
            BY <3>3, <5>2
          <5>4. FALSE
            BY <4>2, <5>3
          <5>5. QED
            BY <5>4
        <4>3. QED
          BY <4>1, <4>2
      <3>5. holds_lock'[y] = (IF y = n THEN TRUE ELSE holds_lock[y])
        BY <2>1, <2>1a DEF RecvGrant, Z3
      <3>6. y = n
        <4>1. CASE y = n
          BY <4>1
        <4>2. CASE y # n
          <5>1. holds_lock[y]
            BY <3>5, <4>2, Z3
          <5>2. FALSE
            BY <3>2, <5>1
          <5>3. QED
            BY <5>2
        <4>3. QED
          BY <4>1, <4>2
      <3>7. QED
        BY <3>4, <3>6
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, RecvGrant
    <2>10. StrConj_6'
      <3> SUFFICES ASSUME NEW x \in Node,
                         grant_msg'[x]
                   PROVE ~server_holds_lock' /\ (\A y \in Node : ~holds_lock'[y])
        BY DEF StrConj_6
      <3>1. grant_msg[n]
        BY <2>1 DEF RecvGrant
      <3>2. CASE x = n
        <4>1. grant_msg'[n] = FALSE
          BY <2>1 DEF RecvGrant
        <4>2. FALSE
          BY <3>2, <4>1, Z3
        <4>3. QED
          BY <4>2
      <3>3. CASE x # n
        <4>1. grant_msg[x]
          BY <2>1, <3>3 DEF RecvGrant, Z3
        <4>2. x = n
          BY <3>1, <4>1 DEF IndAuto, StrConj_2
        <4>3. FALSE
          BY <3>3, <4>2
        <4>4. QED
          BY <4>3
      <3>4. QED
        BY <3>2, <3>3
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, RecvGrant
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>4. CASE \E n \in Node : Unlock(n)
    <2>1. PICK n \in Node : Unlock(n)
      BY <1>4
    <2>1a. DOMAIN unlock_msg = Node
      BY DEF IndAuto, TypeOK
    <2>1b. DOMAIN holds_lock = Node
      BY DEF IndAuto, TypeOK
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Unlock
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, Unlock
    <2>4. StrConj_0'
      <3> SUFFICES ASSUME NEW x \in Node,
                         unlock_msg'[x]
                   PROVE ~holds_lock'[x]
        BY DEF StrConj_0
      <3>1. holds_lock[n]
        BY <2>1 DEF Unlock
      <3>2. unlock_msg[x] => x = n
        BY <3>1 DEF IndAuto, StrConj_4
      <3>3. CASE x = n
        <4>1. holds_lock'[n] = FALSE
          BY <2>1, <2>1b DEF Unlock, Z3
        <4>2. QED
          BY <3>3, <4>1, Z3
      <3>4. CASE x # n
        <4>1. unlock_msg'[x] = unlock_msg[x]
          BY <2>1, <2>1a, <3>4 DEF Unlock, Z3
        <4>2. unlock_msg[x]
          BY <4>1, Z3
        <4>3. x = n
          BY <3>2, <4>2
        <4>4. FALSE
          BY <3>4, <4>3
        <4>5. QED
          BY <4>4
      <3>5. QED
        BY <3>3, <3>4
    <2>5. StrConj_1'
      <3>1. \A x \in Node : ~grant_msg[x]
        <4> SUFFICES ASSUME NEW x \in Node
                     PROVE ~grant_msg[x]
          OBVIOUS
        <4>1. holds_lock[n]
          BY <2>1 DEF Unlock
        <4>2. CASE grant_msg[x]
          <5>1. ~server_holds_lock /\ (\A y \in Node : ~holds_lock[y])
            BY <4>2 DEF IndAuto, StrConj_6
          <5>2. ~holds_lock[n]
            BY <5>1
          <5>3. FALSE
            BY <4>1, <5>2
          <5>4. QED
            BY <5>3
        <4>3. CASE ~grant_msg[x]
          BY <4>3
        <4>4. QED
          BY <4>2, <4>3
      <3>2. QED
        BY <3>1, <2>1, Z3 DEF StrConj_1, Unlock
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, Unlock
    <2>7. StrConj_3'
      <3>1. \A x \in Node : ~grant_msg[x]
        <4> SUFFICES ASSUME NEW x \in Node
                     PROVE ~grant_msg[x]
          OBVIOUS
        <4>1. holds_lock[n]
          BY <2>1 DEF Unlock
        <4>2. CASE grant_msg[x]
          <5>1. ~server_holds_lock /\ (\A y \in Node : ~holds_lock[y])
            BY <4>2 DEF IndAuto, StrConj_6
          <5>2. ~holds_lock[n]
            BY <5>1
          <5>3. FALSE
            BY <4>1, <5>2
          <5>4. QED
            BY <5>3
        <4>3. CASE ~grant_msg[x]
          BY <4>3
        <4>4. QED
          BY <4>2, <4>3
      <3>2. QED
        BY <3>1, <2>1, Z3 DEF StrConj_3, Unlock
    <2>8. StrConj_4'
      <3>1. \A x \in Node : unlock_msg[x] => x = n
        <4> SUFFICES ASSUME NEW x \in Node, unlock_msg[x]
                     PROVE x = n
          OBVIOUS
        <4>1. holds_lock[n]
          BY <2>1 DEF Unlock
        <4>2. QED
          BY <4>1 DEF IndAuto, StrConj_4
      <3>2. \A y \in Node : ~holds_lock'[y]
        <4> SUFFICES ASSUME NEW y \in Node
                     PROVE ~holds_lock'[y]
          OBVIOUS
        <4>1. holds_lock[n]
          BY <2>1 DEF Unlock
        <4>2. CASE holds_lock'[y]
          <5>1. holds_lock[y]
            BY <2>1, <4>2 DEF Unlock, Z3
          <5>2. y # n
            BY <2>1, <4>2 DEF Unlock, Z3
          <5>3. y = n
            BY <4>1, <5>1 DEF IndAuto, Safety
          <5>4. FALSE
            BY <5>2, <5>3
          <5>5. QED
            BY <5>4
        <4>3. CASE ~holds_lock'[y]
          BY <4>3
        <4>4. QED
          BY <4>2, <4>3
      <3>3. QED
        BY <3>1, <3>2, <2>1, Z3 DEF StrConj_4, Unlock
    <2>9. StrConj_5'
      <3> SUFFICES ASSUME NEW x \in Node,
                         NEW y \in Node,
                         unlock_msg'[x],
                         unlock_msg'[y]
                   PROVE x = y
        BY DEF StrConj_5
      <3>1. holds_lock[n]
        BY <2>1 DEF Unlock
      <3>2. unlock_msg[x] => x = n
        BY <3>1 DEF IndAuto, StrConj_4
      <3>3. unlock_msg[y] => y = n
        BY <3>1 DEF IndAuto, StrConj_4
      <3>4. CASE x = n
        <4>1. CASE y = n
          BY <3>4, <4>1
        <4>2. CASE y # n
          <5>1. unlock_msg'[y] = unlock_msg[y]
            BY <2>1, <2>1a, <4>2 DEF Unlock, Z3
          <5>2. unlock_msg[y]
            BY <5>1, Z3
          <5>3. y = n
            BY <3>3, <5>2
          <5>4. FALSE
            BY <4>2, <5>3
          <5>5. QED
            BY <5>4
        <4>3. QED
          BY <4>1, <4>2
      <3>5. CASE x # n
        <4>1. unlock_msg'[x] = unlock_msg[x]
          BY <2>1, <2>1a, <3>5 DEF Unlock, Z3
        <4>2. unlock_msg[x]
          BY <4>1, Z3
        <4>3. x = n
          BY <3>2, <4>2
        <4>4. FALSE
          BY <3>5, <4>3
        <4>5. QED
          BY <4>4
      <3>6. QED
        BY <3>4, <3>5
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, Unlock
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, Unlock
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>5. CASE \E n \in Node : RecvUnlock(n)
    <2>1. PICK n \in Node : RecvUnlock(n)
      BY <1>5
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, RecvUnlock
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, RecvUnlock
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, RecvUnlock
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, RecvUnlock
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, RecvUnlock
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, RecvUnlock
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, RecvUnlock
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, RecvUnlock
    <2>10. StrConj_6'
      <3>1. \A x \in Node : ~grant_msg[x]
        <4> SUFFICES ASSUME NEW x \in Node
                     PROVE ~grant_msg[x]
          OBVIOUS
        <4>1. unlock_msg[n]
          BY <2>1 DEF RecvUnlock
        <4>2. CASE grant_msg[x]
          <5>1. x = n
            BY <4>1, <4>2 DEF IndAuto, StrConj_3
          <5>2. ~(grant_msg[n] /\ unlock_msg[n])
            BY DEF IndAuto, StrConj_1
          <5>3. FALSE
            BY <4>1, <4>2, <5>1, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>3. CASE ~grant_msg[x]
          BY <4>3
        <4>4. QED
          BY <4>2, <4>3
      <3>2. QED
        BY <3>1, <2>1, Z3 DEF StrConj_6, RecvUnlock
    <2>11. StrConj_7'
      <3>1. \A x \in Node : ~grant_msg[x]
        <4> SUFFICES ASSUME NEW x \in Node
                     PROVE ~grant_msg[x]
          OBVIOUS
        <4>1. unlock_msg[n]
          BY <2>1 DEF RecvUnlock
        <4>2. CASE grant_msg[x]
          <5>1. x = n
            BY <4>1, <4>2 DEF IndAuto, StrConj_3
          <5>2. ~(grant_msg[n] /\ unlock_msg[n])
            BY DEF IndAuto, StrConj_1
          <5>3. FALSE
            BY <4>1, <4>2, <5>1, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>3. CASE ~grant_msg[x]
          BY <4>3
        <4>4. QED
          BY <4>2, <4>3
      <3>2. \A x \in Node : ~holds_lock[x]
        <4> SUFFICES ASSUME NEW x \in Node
                     PROVE ~holds_lock[x]
          OBVIOUS
        <4>1. unlock_msg[n]
          BY <2>1 DEF RecvUnlock
        <4>2. CASE holds_lock[x]
          <5>1. x = n
            BY <4>1, <4>2 DEF IndAuto, StrConj_4
          <5>2. ~holds_lock[n]
            BY <4>1 DEF IndAuto, StrConj_0
          <5>3. FALSE
            BY <4>2, <5>1, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>3. CASE ~holds_lock[x]
          BY <4>3
        <4>4. QED
          BY <4>2, <4>3
      <3>3. \A x \in Node : unlock_msg[x] => x = n
        <4> SUFFICES ASSUME NEW x \in Node, unlock_msg[x]
                     PROVE x = n
          OBVIOUS
        <4>1. unlock_msg[n]
          BY <2>1 DEF RecvUnlock
        <4>2. QED
          BY <4>1 DEF IndAuto, StrConj_5
      <3>4. QED
        BY <3>1, <3>2, <3>3, <2>1, Z3 DEF StrConj_7, RecvUnlock
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>6. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Next, IndAuto

====
