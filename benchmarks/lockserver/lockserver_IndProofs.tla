---- MODULE lockserver_IndProofs ----
EXTENDS lockserver, Functions, TLAPS

\* I3DP result source:
\* outputs/benchmarks/lockserver.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A c \in Client : \A s \in Server : s \in clientlocks[c] => semaphore[s] = FALSE

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ \A c \in Client : \A s \in Server : s \in clientlocks[c] => semaphore[s] = FALSE

THEOREM Init => IndAuto
  BY DEF Init, TypeOK, Safety, StrConj_0, IndAuto

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E c \in Client, s \in Server : Connect(c, s)
    <2>1. PICK c \in Client, s \in Server : Connect(c, s)
      BY <1>1
    <2>2. DOMAIN semaphore = Server
      BY DEF IndAuto, TypeOK
    <2>3. DOMAIN clientlocks = Client
      BY DEF IndAuto, TypeOK
    <2>4. \A ck \in Client : s \notin clientlocks[ck]
      <3> SUFFICES ASSUME NEW ck \in Client
                   PROVE s \notin clientlocks[ck]
        OBVIOUS
      <3>1. CASE s \in clientlocks[ck]
        <4>1. semaphore[s] = FALSE
          BY <3>1 DEF IndAuto, StrConj_0
        <4>2. FALSE
          BY <2>1, <4>1 DEF Connect
        <4>3. QED
          BY <4>2
      <3>2. CASE s \notin clientlocks[ck]
        BY <3>2
      <3>3. QED
        BY <3>1, <3>2
    <2>5. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Connect
    <2>6. Safety'
      <3> SUFFICES ASSUME NEW ci \in Client,
                         NEW cj \in Client,
                         clientlocks'[ci] \cap clientlocks'[cj] # {}
                   PROVE ci = cj
        BY DEF Safety
      <3>1. ci \in DOMAIN clientlocks
        BY <2>3
      <3>2. cj \in DOMAIN clientlocks
        BY <2>3
      <3>3. clientlocks'[ci] = IF ci = c THEN clientlocks[c] \cup {s} ELSE clientlocks[ci]
        BY <2>1, <3>1, Z3 DEF Connect
      <3>4. clientlocks'[cj] = IF cj = c THEN clientlocks[c] \cup {s} ELSE clientlocks[cj]
        BY <2>1, <3>2, Z3 DEF Connect
      <3>5. \E x \in clientlocks'[ci] \cap clientlocks'[cj] : TRUE
        BY Z3
      <3>6. PICK x \in clientlocks'[ci] \cap clientlocks'[cj] : TRUE
        BY <3>5
      <3>7. CASE ci = c /\ cj = c
        BY <3>7
      <3>8. CASE ci = c /\ cj # c
        <4>1. CASE x = s
          <5>1. s \in clientlocks[cj]
            BY <3>4, <3>6, <3>8, <4>1, Z3
          <5>2. FALSE
            BY <2>4, <3>8, <5>1
          <5>3. QED
            BY <5>2
        <4>2. CASE x # s
          <5>1. x \in clientlocks[c] \cap clientlocks[cj]
            BY <3>3, <3>4, <3>6, <3>8, <4>2, Z3
          <5>2. c = cj
            BY <5>1 DEF IndAuto, Safety
          <5>3. QED
            BY <3>8, <5>2
        <4>3. QED
          BY <4>1, <4>2
      <3>9. CASE ci # c /\ cj = c
        <4>1. CASE x = s
          <5>1. s \in clientlocks[ci]
            BY <3>3, <3>6, <3>9, <4>1, Z3
          <5>2. FALSE
            BY <2>4, <3>9, <5>1
          <5>3. QED
            BY <5>2
        <4>2. CASE x # s
          <5>1. x \in clientlocks[ci] \cap clientlocks[c]
            BY <3>3, <3>4, <3>6, <3>9, <4>2, Z3
          <5>2. ci = c
            BY <5>1 DEF IndAuto, Safety
          <5>3. QED
            BY <3>9, <5>2
        <4>3. QED
          BY <4>1, <4>2
      <3>10. CASE ci # c /\ cj # c
        <4>1. x \in clientlocks[ci] \cap clientlocks[cj]
          BY <3>3, <3>4, <3>6, <3>10, Z3
        <4>2. QED
          BY <4>1 DEF IndAuto, Safety
      <3>11. QED
        BY <3>7, <3>8, <3>9, <3>10
    <2>7. StrConj_0'
      <3> SUFFICES ASSUME NEW c0 \in Client,
                         NEW s0 \in clientlocks'[c0]
                   PROVE semaphore'[s0] = FALSE
        BY DEF StrConj_0
      <3>1. c0 \in DOMAIN clientlocks
        BY <2>3
      <3>2. clientlocks'[c0] = IF c0 = c THEN clientlocks[c] \cup {s} ELSE clientlocks[c0]
        BY <2>1, <3>1, Z3 DEF Connect
      <3>3. s0 \in Server
        BY <2>5 DEF TypeOK
      <3>4. s0 \in DOMAIN semaphore
        BY <2>2, <3>3
      <3>5. semaphore'[s0] = IF s0 = s THEN FALSE ELSE semaphore[s0]
        BY <2>1, <3>4, Z3 DEF Connect
      <3>6. CASE c0 = c
        <4>1. CASE s0 = s
          <5>1. QED
            BY <3>5, <4>1, Z3
        <4>2. CASE s0 # s
          <5>1. s0 \in clientlocks[c]
            BY <3>2, <3>6, <4>2, Z3
          <5>2. semaphore[s0] = FALSE
            BY <3>3, <5>1 DEF IndAuto, StrConj_0
          <5>3. QED
            BY <3>5, <4>2, <5>2, Z3
        <4>3. QED
          BY <4>1, <4>2
      <3>7. CASE c0 # c
        <4>1. s0 \in clientlocks[c0]
          BY <3>2, <3>7, Z3
        <4>2. semaphore[s0] = FALSE
          BY <3>3, <4>1 DEF IndAuto, StrConj_0
        <4>3. QED
          BY <3>5, <4>2, Z3
      <3>8. QED
        BY <3>6, <3>7
    <2>8. QED
      BY <2>5, <2>6, <2>7 DEF IndAuto, StrConj_0
  <1>2. CASE \E c \in Client, s \in Server : Disconnect(c, s)
    <2>1. PICK c \in Client, s \in Server : Disconnect(c, s)
      BY <1>2
    <2>2. DOMAIN semaphore = Server
      BY DEF IndAuto, TypeOK
    <2>3. DOMAIN clientlocks = Client
      BY DEF IndAuto, TypeOK
    <2>4. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Disconnect
    <2>5. Safety'
      <3> SUFFICES ASSUME NEW ci \in Client,
                         NEW cj \in Client,
                         clientlocks'[ci] \cap clientlocks'[cj] # {}
                   PROVE ci = cj
        BY DEF Safety
      <3>1. ci \in DOMAIN clientlocks
        BY <2>3
      <3>2. cj \in DOMAIN clientlocks
        BY <2>3
      <3>3. clientlocks'[ci] = IF ci = c THEN clientlocks[c] \ {s} ELSE clientlocks[ci]
        BY <2>1, <3>1, Z3 DEF Disconnect
      <3>4. clientlocks'[cj] = IF cj = c THEN clientlocks[c] \ {s} ELSE clientlocks[cj]
        BY <2>1, <3>2, Z3 DEF Disconnect
      <3>5. \E x \in clientlocks'[ci] \cap clientlocks'[cj] : TRUE
        BY Z3
      <3>6. PICK x \in clientlocks'[ci] \cap clientlocks'[cj] : TRUE
        BY <3>5
      <3>7. x \in clientlocks[ci] \cap clientlocks[cj]
        BY <3>3, <3>4, <3>6, Z3
      <3>8. QED
        BY <3>7 DEF IndAuto, Safety
    <2>6. StrConj_0'
      <3> SUFFICES ASSUME NEW c0 \in Client,
                         NEW s0 \in clientlocks'[c0]
                   PROVE semaphore'[s0] = FALSE
        BY DEF StrConj_0
      <3>1. c0 \in DOMAIN clientlocks
        BY <2>3
      <3>2. clientlocks'[c0] = IF c0 = c THEN clientlocks[c] \ {s} ELSE clientlocks[c0]
        BY <2>1, <3>1, Z3 DEF Disconnect
      <3>3. s0 \in Server
        BY <2>4 DEF TypeOK
      <3>4. s0 \in DOMAIN semaphore
        BY <2>2, <3>3
      <3>5. semaphore'[s0] = IF s0 = s THEN TRUE ELSE semaphore[s0]
        BY <2>1, <3>4, Z3 DEF Disconnect
      <3>6. CASE c0 = c
        <4>1. s0 \in clientlocks[c] \ {s}
          BY <3>2, <3>6, Z3
        <4>2. s0 \in clientlocks[c]
          BY <4>1, Z3
        <4>3. s0 # s
          BY <4>1, Z3
        <4>4. semaphore[s0] = FALSE
          BY <3>3, <4>2 DEF IndAuto, StrConj_0
        <4>5. QED
          BY <3>5, <4>3, <4>4, Z3
      <3>7. CASE c0 # c
        <4>1. s0 \in clientlocks[c0]
          BY <3>2, <3>7, Z3
        <4>2. CASE s0 = s
          <5>1. s \in clientlocks[c0] \cap clientlocks[c]
            BY <2>1, <4>1, <4>2, Z3 DEF Disconnect
          <5>2. c0 = c
            BY <5>1 DEF IndAuto, Safety
          <5>3. FALSE
            BY <3>7, <5>2
          <5>4. QED
            BY <5>3
        <4>3. CASE s0 # s
          <5>1. semaphore[s0] = FALSE
            BY <3>3, <4>1 DEF IndAuto, StrConj_0
          <5>2. QED
            BY <3>5, <4>3, <5>1, Z3
        <4>4. QED
          BY <4>2, <4>3
      <3>8. QED
        BY <3>6, <3>7
    <2>7. QED
      BY <2>4, <2>5, <2>6 DEF IndAuto, StrConj_0
  <1>3. QED
    BY <1>1, <1>2 DEF Next

====
