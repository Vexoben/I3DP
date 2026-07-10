---- MODULE sharded_kv_IndProofs ----
EXTENDS sharded_kv, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/sharded_kv.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A k \in Key : \A i, j \in Node : (k \in owner[i] /\ k \in owner[j]) => i = j

StrConj_1 ==
  \A n \in Node, k \in Key, v \in Value :
    <<n, k, v>> \in transfer_msg => \A i \in Node : k \notin owner[i]

StrConj_2 ==
  \A n \in Node, k \in Key, v \in Value :
    <<n, k, v>> \in transfer_msg => \A i \in Node : table[i][k] = Nil

StrConj_3 ==
  \A n \in Node : \A k \in Key :
    table[n][k] # Nil => k \in owner[n] \/ (\E v \in Value : <<n, k, v>> \in transfer_msg)

StrConj_4 ==
  \A k \in Key, i, j \in Value, m, n \in Node :
    (<<m, k, i>> \in transfer_msg /\ <<n, k, j>> \in transfer_msg) => (m = n /\ i = j)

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
  <1> SUFFICES ASSUME Init
               PROVE IndAuto
    OBVIOUS
  <1>1. TypeOK
    BY DEF Init, TypeOK
  <1>2. Safety
    <2> SUFFICES ASSUME NEW n1 \in Node,
                         NEW n2 \in Node,
                         NEW k \in Key,
                         NEW v1 \in Value,
                         NEW v2 \in Value,
                         table[n1][k] = v1,
                         table[n2][k] = v2
                 PROVE n1 = n2 /\ v1 = v2
      BY DEF Safety
    <2>1. table[n1][k] = Nil /\ table[n2][k] = Nil
      BY DEF Init
    <2>2. FALSE
      BY <2>1, NilType
    <2>3. QED
      BY <2>2
  <1>3. StrConj_0
    BY DEF Init, StrConj_0
  <1>4. StrConj_1
    BY DEF Init, StrConj_1
  <1>5. StrConj_2
    BY DEF Init, StrConj_2
  <1>6. StrConj_3
    <2> SUFFICES ASSUME NEW n \in Node,
                         NEW k \in Key,
                         table[n][k] # Nil
                 PROVE k \in owner[n] \/ (\E v \in Value : <<n, k, v>> \in transfer_msg)
      BY DEF StrConj_3
    <2>1. table[n][k] = Nil
      BY DEF Init
    <2>2. FALSE
      BY <2>1, Z3
    <2>3. QED
      BY <2>2
  <1>7. StrConj_4
    BY DEF Init, StrConj_4
  <1>8. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF IndAuto

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E k \in Key, v \in Value, n_old, n_new \in Node : Reshard(k, v, n_old, n_new)
    <2>1. PICK k \in Key, v \in Value, n_old, n_new \in Node : Reshard(k, v, n_old, n_new)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1 DEF IndAuto, TypeOK, Reshard
    <2>3. StrConj_0'
      <3> SUFFICES ASSUME NEW k1 \in Key,
                         NEW i \in Node,
                         NEW j \in Node,
                         k1 \in owner'[i],
                         k1 \in owner'[j]
                   PROVE i = j
        BY DEF StrConj_0
      <3>1. CASE i = n_old /\ j = n_old
        BY <3>1
      <3>2. CASE i = n_old /\ j # n_old
        <4>1. i \in DOMAIN owner /\ j \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[i] = owner[i] \ {k}
          BY <2>1, <3>2, <4>1 DEF Reshard
        <4>3. owner'[j] = owner[j]
          BY <2>1, <3>2, <4>1 DEF Reshard
        <4>4. k1 \in owner[i] /\ k1 \in owner[j]
          BY <3>2, <4>2, <4>3, Z3
        <4>5. FALSE
          BY <3>2, <4>4 DEF IndAuto, StrConj_0, Z3
        <4>6. QED
          BY <4>5
      <3>3. CASE i # n_old /\ j = n_old
        <4>1. i \in DOMAIN owner /\ j \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[i] = owner[i]
          BY <2>1, <3>3, <4>1 DEF Reshard
        <4>3. owner'[j] = owner[j] \ {k}
          BY <2>1, <3>3, <4>1 DEF Reshard
        <4>4. k1 \in owner[i] /\ k1 \in owner[j]
          BY <3>3, <4>2, <4>3, Z3
        <4>5. FALSE
          BY <3>3, <4>4 DEF IndAuto, StrConj_0, Z3
        <4>6. QED
          BY <4>5
      <3>4. CASE i # n_old /\ j # n_old
        <4>1. i \in DOMAIN owner /\ j \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[i] = owner[i] /\ owner'[j] = owner[j]
          BY <2>1, <3>4, <4>1 DEF Reshard
        <4>3. k1 \in owner[i] /\ k1 \in owner[j]
          BY <4>2, Z3
        <4>4. QED
          BY <4>3 DEF IndAuto, StrConj_0
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4
    <2>4. StrConj_1'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW k1 \in Key,
                         NEW v1 \in Value,
                         <<n1, k1, v1>> \in transfer_msg',
                         NEW i \in Node,
                         k1 \in owner'[i]
                   PROVE FALSE
        BY DEF StrConj_1
      <3>1. k \in owner[n_old]
        <4>1. table[n_old][k] # Nil
          BY <2>1, NilType DEF Reshard, Z3
        <4>2. k \in owner[n_old] \/ (\E v2 \in Value : <<n_old, k, v2>> \in transfer_msg)
          BY <4>1 DEF IndAuto, StrConj_3
        <4>3. CASE k \in owner[n_old]
          BY <4>3
        <4>4. CASE \E v2 \in Value : <<n_old, k, v2>> \in transfer_msg
          <5>1. PICK v2 \in Value : <<n_old, k, v2>> \in transfer_msg
            BY <4>4
          <5>2. table[n_old][k] = Nil
            BY <5>1 DEF IndAuto, StrConj_2
          <5>3. FALSE
            BY <4>1, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>5. QED
          BY <4>2, <4>3, <4>4, Z3
      <3>2. CASE <<n1, k1, v1>> = <<n_new, k, v>>
        <4>1. CASE i = n_old
          <5>1. i \in DOMAIN owner
            BY DEF IndAuto, TypeOK
          <5>2. owner'[i] = owner[i] \ {k}
            BY <2>1, <4>1, <5>1 DEF Reshard
          <5>3. FALSE
            BY <3>1, <3>2, <4>1, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>2. CASE i # n_old
          <5>1. i \in DOMAIN owner
            BY DEF IndAuto, TypeOK
          <5>2. owner'[i] = owner[i]
            BY <2>1, <4>2, <5>1 DEF Reshard
          <5>3. FALSE
            BY <3>1, <3>2, <4>2, <5>2 DEF IndAuto, StrConj_0
          <5>4. QED
            BY <5>3
        <4>3. QED
          BY <4>1, <4>2
      <3>3. CASE <<n1, k1, v1>> \in transfer_msg
        <4>1. CASE i = n_old
          <5>1. i \in DOMAIN owner
            BY DEF IndAuto, TypeOK
          <5>2. owner'[i] = owner[i] \ {k}
            BY <2>1, <4>1, <5>1 DEF Reshard
          <5>3. FALSE
            BY <3>3, <5>2 DEF IndAuto, StrConj_1, Z3
          <5>4. QED
            BY <5>3
        <4>2. CASE i # n_old
          <5>1. i \in DOMAIN owner
            BY DEF IndAuto, TypeOK
          <5>2. owner'[i] = owner[i]
            BY <2>1, <4>2, <5>1 DEF Reshard
          <5>3. FALSE
            BY <3>3, <5>2 DEF IndAuto, StrConj_1, Z3
          <5>4. QED
            BY <5>3
        <4>3. QED
          BY <4>1, <4>2
      <3>4. transfer_msg' = transfer_msg \cup {<<n_new, k, v>>}
        BY <2>1 DEF Reshard
      <3>5. QED
        BY <3>2, <3>3, <3>4, Z3
    <2>5. StrConj_2'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW k1 \in Key,
                         NEW v1 \in Value,
                         <<n1, k1, v1>> \in transfer_msg',
                         NEW i \in Node
                   PROVE table'[i][k1] = Nil
        BY DEF StrConj_2
      <3>1. k \in owner[n_old]
        <4>1. table[n_old][k] # Nil
          BY <2>1, NilType DEF Reshard, Z3
        <4>2. k \in owner[n_old] \/ (\E v2 \in Value : <<n_old, k, v2>> \in transfer_msg)
          BY <4>1 DEF IndAuto, StrConj_3
        <4>3. CASE k \in owner[n_old]
          BY <4>3
        <4>4. CASE \E v2 \in Value : <<n_old, k, v2>> \in transfer_msg
          <5>1. PICK v2 \in Value : <<n_old, k, v2>> \in transfer_msg
            BY <4>4
          <5>2. table[n_old][k] = Nil
            BY <5>1 DEF IndAuto, StrConj_2
          <5>3. FALSE
            BY <4>1, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>5. QED
          BY <4>2, <4>3, <4>4, Z3
      <3>2. CASE <<n1, k1, v1>> = <<n_new, k, v>>
        <4>1. CASE i = n_old
          <5>1. n_old \in DOMAIN table
            BY DEF IndAuto, TypeOK
          <5>2. k \in DOMAIN table[n_old]
            BY DEF IndAuto, TypeOK
          <5>3. table'[i][k1] = Nil
            BY <2>1, <3>2, <4>1, <5>1, <5>2 DEF Reshard
          <5>4. QED
            BY <5>3
        <4>2. CASE i # n_old
          <5>1. i \in DOMAIN table
            BY DEF IndAuto, TypeOK
          <5>2. k \in DOMAIN table[i]
            BY DEF IndAuto, TypeOK
          <5>3. table'[i][k] = table[i][k]
            BY <2>1, <4>2, <5>1, <5>2 DEF Reshard
          <5>4. CASE table[i][k] = Nil
            <6>1. QED
              BY <3>2, <5>3, <5>4
          <5>5. CASE table[i][k] # Nil
            <6>1. k \in owner[i] \/ (\E v2 \in Value : <<i, k, v2>> \in transfer_msg)
              BY <5>5 DEF IndAuto, StrConj_3
            <6>2. CASE k \in owner[i]
              <7>1. FALSE
                BY <3>1, <4>2, <6>2 DEF IndAuto, StrConj_0
              <7>2. QED
                BY <7>1
            <6>3. CASE \E v2 \in Value : <<i, k, v2>> \in transfer_msg
              <7>1. PICK v2 \in Value : <<i, k, v2>> \in transfer_msg
                BY <6>3
              <7>2. FALSE
                BY <3>1, <7>1 DEF IndAuto, StrConj_1, Z3
              <7>3. QED
                BY <7>2
            <6>4. ~(k \in owner[i])
              BY <3>1, <4>2 DEF IndAuto, StrConj_0, Z3
            <6>5. ~(\E v2 \in Value : <<i, k, v2>> \in transfer_msg)
              <7>1. SUFFICES ASSUME \E v2 \in Value : <<i, k, v2>> \in transfer_msg
                             PROVE FALSE
                BY Z3
              <7>2. PICK v2 \in Value : <<i, k, v2>> \in transfer_msg
                BY <7>1
              <7>3. FALSE
                BY <3>1, <7>2 DEF IndAuto, StrConj_1, Z3
              <7>4. QED
                BY <7>3
            <6>6. FALSE
              BY <6>1, <6>4, <6>5, Z3
            <6>7. QED
              BY <6>6
          <5>6. QED
            BY <5>4, <5>5
        <4>3. QED
          BY <4>1, <4>2
      <3>3. CASE <<n1, k1, v1>> \in transfer_msg
        <4>1. CASE i = n_old /\ k1 = k
          <5>1. FALSE
            BY <3>1, <3>3, <4>1 DEF IndAuto, StrConj_1, Z3
          <5>2. QED
            BY <5>1
        <4>2. CASE i = n_old /\ k1 # k
          <5>1. n_old \in DOMAIN table
            BY DEF IndAuto, TypeOK
          <5>2. k1 \in DOMAIN table[n_old]
            BY DEF IndAuto, TypeOK
          <5>3. table'[n_old][k1] = table[n_old][k1]
            BY <2>1, <4>2, <5>1, <5>2 DEF Reshard
          <5>4. table[n_old][k1] = Nil
            BY <3>3 DEF IndAuto, StrConj_2
          <5>5. QED
            BY <4>2, <5>3, <5>4, Z3
        <4>3. CASE i # n_old
          <5>1. i \in DOMAIN table
            BY DEF IndAuto, TypeOK
          <5>2. k1 \in DOMAIN table[i]
            BY DEF IndAuto, TypeOK
          <5>3. table'[i][k1] = table[i][k1]
            BY <2>1, <4>3, <5>1, <5>2 DEF Reshard
          <5>4. table[i][k1] = Nil
            BY <3>3 DEF IndAuto, StrConj_2
          <5>5. QED
            BY <4>3, <5>3, <5>4, Z3
        <4>4. QED
          BY <4>1, <4>2, <4>3
      <3>4. transfer_msg' = transfer_msg \cup {<<n_new, k, v>>}
        BY <2>1 DEF Reshard
      <3>5. QED
        BY <3>2, <3>3, <3>4, Z3
    <2>6. StrConj_3'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW k1 \in Key,
                         table'[n1][k1] # Nil
                   PROVE k1 \in owner'[n1] \/ (\E v1 \in Value : <<n1, k1, v1>> \in transfer_msg')
        BY DEF StrConj_3
      <3>1. CASE n1 = n_old /\ k1 = k
        <4>1. n_old \in DOMAIN table
          BY DEF IndAuto, TypeOK
        <4>2. k \in DOMAIN table[n_old]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n_old][k] = Nil
          BY <2>1, <4>1, <4>2 DEF Reshard
        <4>4. FALSE
          BY <3>1, <4>3, Z3
        <4>5. QED
          BY <4>4
      <3>2. CASE n1 = n_old /\ k1 # k
        <4>1. n_old \in DOMAIN table /\ n_old \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[n_old]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n_old][k1] = table[n_old][k1]
          BY <2>1, <3>2, <4>1, <4>2 DEF Reshard
        <4>4. k1 \in owner[n_old] \/ (\E v1 \in Value : <<n_old, k1, v1>> \in transfer_msg)
          BY <3>2, <4>3 DEF IndAuto, StrConj_3
        <4>5. owner'[n_old] = owner[n_old] \ {k}
          BY <2>1, <4>1 DEF Reshard
        <4>6. CASE k1 \in owner[n_old]
          <5>1. k1 \in owner'[n_old]
            BY <3>2, <4>5, <4>6, Z3
          <5>2. k1 \in owner'[n1] \/ (\E x \in Value : <<n1, k1, x>> \in transfer_msg')
            BY <3>2, <5>1, Z3
          <5>3. QED
            BY <5>2
        <4>7. CASE \E v1 \in Value : <<n_old, k1, v1>> \in transfer_msg
          <5>1. PICK v1 \in Value : <<n_old, k1, v1>> \in transfer_msg
            BY <4>7
          <5>2. <<n_old, k1, v1>> \in transfer_msg'
            BY <2>1, <5>1 DEF Reshard, Z3
          <5>3. \E x \in Value : <<n1, k1, x>> \in transfer_msg'
            BY <3>2, <5>2, Z3
          <5>4. QED
            BY <5>3, Z3
        <4>8. QED
          BY <4>4, <4>6, <4>7, Z3
      <3>3. CASE n1 # n_old
        <4>1. n1 \in DOMAIN table /\ n1 \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[n1]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n1][k1] = table[n1][k1]
          BY <2>1, <3>3, <4>1, <4>2 DEF Reshard
        <4>4. owner'[n1] = owner[n1]
          BY <2>1, <3>3, <4>1 DEF Reshard
        <4>5. k1 \in owner[n1] \/ (\E v1 \in Value : <<n1, k1, v1>> \in transfer_msg)
          BY <3>3, <4>3 DEF IndAuto, StrConj_3
        <4>6. CASE k1 \in owner[n1]
          <5>1. k1 \in owner'[n1]
            BY <4>4, <4>6, Z3
          <5>2. k1 \in owner'[n1] \/ (\E x \in Value : <<n1, k1, x>> \in transfer_msg')
            BY <5>1, Z3
          <5>3. QED
            BY <5>2
        <4>7. CASE \E v1 \in Value : <<n1, k1, v1>> \in transfer_msg
          <5>1. PICK v1 \in Value : <<n1, k1, v1>> \in transfer_msg
            BY <4>7
          <5>2. <<n1, k1, v1>> \in transfer_msg'
            BY <2>1, <5>1 DEF Reshard, Z3
          <5>3. \E x \in Value : <<n1, k1, x>> \in transfer_msg'
            BY <5>2, Z3
          <5>4. QED
            BY <5>3, Z3
        <4>8. QED
          BY <4>5, <4>6, <4>7, Z3
      <3>4. transfer_msg' = transfer_msg \cup {<<n_new, k, v>>}
        BY <2>1 DEF Reshard
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4, Z3
    <2>7. StrConj_4'
      <3> SUFFICES ASSUME NEW k1 \in Key,
                         NEW i \in Value,
                         NEW j \in Value,
                         NEW m \in Node,
                         NEW n1 \in Node,
                         <<m, k1, i>> \in transfer_msg',
                         <<n1, k1, j>> \in transfer_msg'
                   PROVE m = n1 /\ i = j
        BY DEF StrConj_4
      <3>1. k \in owner[n_old]
        <4>1. table[n_old][k] # Nil
          BY <2>1, NilType DEF Reshard, Z3
        <4>2. k \in owner[n_old] \/ (\E v2 \in Value : <<n_old, k, v2>> \in transfer_msg)
          BY <4>1 DEF IndAuto, StrConj_3
        <4>3. CASE k \in owner[n_old]
          BY <4>3
        <4>4. CASE \E v2 \in Value : <<n_old, k, v2>> \in transfer_msg
          <5>1. PICK v2 \in Value : <<n_old, k, v2>> \in transfer_msg
            BY <4>4
          <5>2. table[n_old][k] = Nil
            BY <5>1 DEF IndAuto, StrConj_2
          <5>3. FALSE
            BY <4>1, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>5. QED
          BY <4>2, <4>3, <4>4, Z3
      <3>2. CASE <<m, k1, i>> \in transfer_msg /\ <<n1, k1, j>> \in transfer_msg
        <4>1. QED
          BY <3>2 DEF IndAuto, StrConj_4
      <3>3. CASE <<m, k1, i>> = <<n_new, k, v>> /\ <<n1, k1, j>> \in transfer_msg
        <4>1. FALSE
          BY <3>1, <3>3 DEF IndAuto, StrConj_1, Z3
        <4>2. QED
          BY <4>1
      <3>4. CASE <<n1, k1, j>> = <<n_new, k, v>> /\ <<m, k1, i>> \in transfer_msg
        <4>1. FALSE
          BY <3>1, <3>4 DEF IndAuto, StrConj_1, Z3
        <4>2. QED
          BY <4>1
      <3>5. CASE <<m, k1, i>> = <<n_new, k, v>> /\ <<n1, k1, j>> = <<n_new, k, v>>
        BY <3>5
      <3>6. transfer_msg' = transfer_msg \cup {<<n_new, k, v>>}
        BY <2>1 DEF Reshard
      <3>7. QED
        BY <3>2, <3>3, <3>4, <3>5, <3>6, Z3
    <2>8. Safety'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW n2 \in Node,
                         NEW k1 \in Key,
                         NEW v1 \in Value,
                         NEW v2 \in Value,
                         table'[n1][k1] = v1,
                         table'[n2][k1] = v2
                   PROVE n1 = n2 /\ v1 = v2
        BY DEF Safety
      <3>1. v1 # Nil /\ v2 # Nil
        BY NilType
      <3>2. k1 \in owner'[n1] /\ k1 \in owner'[n2]
        <4>1. k1 \in owner'[n1] \/ (\E v3 \in Value : <<n1, k1, v3>> \in transfer_msg')
          BY <2>6, <3>1 DEF StrConj_3, Z3
        <4>2. k1 \in owner'[n2] \/ (\E v3 \in Value : <<n2, k1, v3>> \in transfer_msg')
          BY <2>6, <3>1 DEF StrConj_3, Z3
        <4>3. ~( \E v3 \in Value : <<n1, k1, v3>> \in transfer_msg')
          <5>1. SUFFICES ASSUME \E v3 \in Value : <<n1, k1, v3>> \in transfer_msg'
                         PROVE FALSE
            BY Z3
          <5>2. PICK v3 \in Value : <<n1, k1, v3>> \in transfer_msg'
            BY <5>1
          <5>3. table'[n1][k1] = Nil
            BY <2>5, <5>2 DEF StrConj_2
          <5>4. FALSE
            BY <3>1, <5>3, Z3
          <5>5. QED
            BY <5>4
        <4>4. ~( \E v3 \in Value : <<n2, k1, v3>> \in transfer_msg')
          <5>1. SUFFICES ASSUME \E v3 \in Value : <<n2, k1, v3>> \in transfer_msg'
                         PROVE FALSE
            BY Z3
          <5>2. PICK v3 \in Value : <<n2, k1, v3>> \in transfer_msg'
            BY <5>1
          <5>3. table'[n2][k1] = Nil
            BY <2>5, <5>2 DEF StrConj_2
          <5>4. FALSE
            BY <3>1, <5>3, Z3
          <5>5. QED
            BY <5>4
        <4>5. QED
          BY <4>1, <4>2, <4>3, <4>4, Z3
      <3>3. n1 = n2
        BY <2>3, <3>2 DEF StrConj_0, Z3
      <3>4. v1 = v2
        BY <3>3, Z3
      <3>5. QED
        BY <3>3, <3>4
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>2. CASE \E n \in Node, k \in Key, v \in Value : RecvTransferMsg(n, k, v)
    <2>1. PICK n \in Node, k \in Key, v \in Value : RecvTransferMsg(n, k, v)
      BY <1>2
    <2>2. TypeOK'
      BY <2>1 DEF IndAuto, TypeOK, RecvTransferMsg
    <2>3. StrConj_0'
      <3> SUFFICES ASSUME NEW k1 \in Key,
                         NEW i \in Node,
                         NEW j \in Node,
                         k1 \in owner'[i],
                         k1 \in owner'[j]
                   PROVE i = j
        BY DEF StrConj_0
      <3>1. CASE i = n /\ j = n
        BY <3>1
      <3>2. CASE i = n /\ j # n
        <4>1. i \in DOMAIN owner /\ j \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[i] = owner[i] \cup {k}
          BY <2>1, <3>2, <4>1 DEF RecvTransferMsg
        <4>3. owner'[j] = owner[j]
          BY <2>1, <3>2, <4>1 DEF RecvTransferMsg
        <4>4. CASE k1 = k
          <5>1. <<n, k, v>> \in transfer_msg
            BY <2>1 DEF RecvTransferMsg
          <5>2. k \notin owner[j]
            BY <5>1 DEF IndAuto, StrConj_1, Z3
          <5>3. FALSE
            BY <3>2, <4>3, <4>4, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>5. CASE k1 # k
          <5>1. k1 \in owner[i] /\ k1 \in owner[j]
            BY <3>2, <4>2, <4>3, <4>5, Z3
          <5>2. FALSE
            BY <3>2, <5>1 DEF IndAuto, StrConj_0, Z3
          <5>3. QED
            BY <5>2
        <4>6. QED
          BY <4>4, <4>5
      <3>3. CASE i # n /\ j = n
        <4>1. i \in DOMAIN owner /\ j \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[i] = owner[i]
          BY <2>1, <3>3, <4>1 DEF RecvTransferMsg
        <4>3. owner'[j] = owner[j] \cup {k}
          BY <2>1, <3>3, <4>1 DEF RecvTransferMsg
        <4>4. CASE k1 = k
          <5>1. <<n, k, v>> \in transfer_msg
            BY <2>1 DEF RecvTransferMsg
          <5>2. k \notin owner[i]
            BY <5>1 DEF IndAuto, StrConj_1, Z3
          <5>3. FALSE
            BY <3>3, <4>2, <4>4, <5>2, Z3
          <5>4. QED
            BY <5>3
        <4>5. CASE k1 # k
          <5>1. k1 \in owner[i] /\ k1 \in owner[j]
            BY <3>3, <4>2, <4>3, <4>5, Z3
          <5>2. FALSE
            BY <3>3, <5>1 DEF IndAuto, StrConj_0, Z3
          <5>3. QED
            BY <5>2
        <4>6. QED
          BY <4>4, <4>5
      <3>4. CASE i # n /\ j # n
        <4>1. i \in DOMAIN owner /\ j \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[i] = owner[i] /\ owner'[j] = owner[j]
          BY <2>1, <3>4, <4>1 DEF RecvTransferMsg
        <4>3. k1 \in owner[i] /\ k1 \in owner[j]
          BY <4>2, Z3
        <4>4. QED
          BY <4>3 DEF IndAuto, StrConj_0
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4
    <2>4. StrConj_1'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW k1 \in Key,
                         NEW v1 \in Value,
                         <<n1, k1, v1>> \in transfer_msg',
                         NEW i \in Node,
                         k1 \in owner'[i]
                   PROVE FALSE
        BY DEF StrConj_1
      <3>1. <<n, k, v>> \in transfer_msg
        BY <2>1 DEF RecvTransferMsg
      <3>2. <<n1, k1, v1>> \in transfer_msg
        BY <2>1 DEF RecvTransferMsg, Z3
      <3>3. CASE i = n
        <4>1. i \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[i] = owner[i] \cup {k}
          BY <2>1, <3>3, <4>1 DEF RecvTransferMsg
        <4>3. CASE k1 = k
          <5>1. <<n1, k1, v1>> = <<n, k, v>>
            BY <3>1, <3>2, <4>3 DEF IndAuto, StrConj_4, Z3
          <5>2. FALSE
            BY <2>1, <3>2, <5>1 DEF RecvTransferMsg, Z3
          <5>3. QED
            BY <5>2
        <4>4. CASE k1 # k
          <5>1. k1 \notin owner[n]
            BY <3>2 DEF IndAuto, StrConj_1, Z3
          <5>2. FALSE
            BY <3>3, <4>2, <4>4, <5>1, Z3
          <5>3. QED
            BY <5>2
        <4>5. QED
          BY <4>3, <4>4
      <3>4. CASE i # n
        <4>1. i \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[i] = owner[i]
          BY <2>1, <3>4, <4>1 DEF RecvTransferMsg
        <4>3. FALSE
          BY <3>2, <3>4, <4>2 DEF IndAuto, StrConj_1, Z3
        <4>4. QED
          BY <4>3
      <3>5. QED
        BY <3>3, <3>4
    <2>5. StrConj_2'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW k1 \in Key,
                         NEW v1 \in Value,
                         <<n1, k1, v1>> \in transfer_msg',
                         NEW i \in Node
                   PROVE table'[i][k1] = Nil
        BY DEF StrConj_2
      <3>1. <<n, k, v>> \in transfer_msg
        BY <2>1 DEF RecvTransferMsg
      <3>2. <<n1, k1, v1>> \in transfer_msg
        BY <2>1 DEF RecvTransferMsg, Z3
      <3>3. CASE i = n /\ k1 = k
        <4>1. <<n1, k1, v1>> = <<n, k, v>>
          BY <3>1, <3>2, <3>3 DEF IndAuto, StrConj_4, Z3
        <4>2. FALSE
          BY <2>1, <3>3, <4>1 DEF RecvTransferMsg, Z3
        <4>3. QED
          BY <4>2
      <3>4. CASE i = n /\ k1 # k
        <4>1. n \in DOMAIN table
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[n]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n][k1] = table[n][k1]
          BY <2>1, <3>4, <4>1, <4>2 DEF RecvTransferMsg
        <4>4. table[n][k1] = Nil
          BY <3>2 DEF IndAuto, StrConj_2
        <4>5. QED
          BY <3>4, <4>3, <4>4, Z3
      <3>5. CASE i # n
        <4>1. i \in DOMAIN table
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[i]
          BY DEF IndAuto, TypeOK
        <4>3. table'[i][k1] = table[i][k1]
          BY <2>1, <3>5, <4>1, <4>2 DEF RecvTransferMsg
        <4>4. table[i][k1] = Nil
          BY <3>2 DEF IndAuto, StrConj_2
        <4>5. QED
          BY <3>5, <4>3, <4>4, Z3
      <3>6. QED
        BY <3>3, <3>4, <3>5
    <2>6. StrConj_3'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW k1 \in Key,
                         table'[n1][k1] # Nil
                   PROVE k1 \in owner'[n1] \/ (\E v1 \in Value : <<n1, k1, v1>> \in transfer_msg')
        BY DEF StrConj_3
      <3>1. CASE n1 = n /\ k1 = k
        <4>1. n \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. owner'[n] = owner[n] \cup {k}
          BY <2>1, <4>1 DEF RecvTransferMsg
        <4>3. QED
          BY <3>1, <4>2, Z3
      <3>2. CASE n1 = n /\ k1 # k
        <4>1. n \in DOMAIN table /\ n \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[n]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n][k1] = table[n][k1]
          BY <2>1, <3>2, <4>1, <4>2 DEF RecvTransferMsg
        <4>4. k1 \in owner[n] \/ (\E v1 \in Value : <<n, k1, v1>> \in transfer_msg)
          BY <3>2, <4>3 DEF IndAuto, StrConj_3
        <4>5. owner'[n] = owner[n] \cup {k}
          BY <2>1, <4>1 DEF RecvTransferMsg
        <4>6. CASE k1 \in owner[n]
          <5>1. k1 \in owner'[n]
            BY <4>5, <4>6, Z3
          <5>2. k1 \in owner'[n1] \/ (\E x \in Value : <<n1, k1, x>> \in transfer_msg')
            BY <3>2, <5>1, Z3
          <5>3. QED
            BY <5>2
        <4>7. CASE \E v1 \in Value : <<n, k1, v1>> \in transfer_msg
          <5>1. PICK v1 \in Value : <<n, k1, v1>> \in transfer_msg
            BY <4>7
          <5>2. <<n, k1, v1>> \in transfer_msg'
            BY <2>1, <3>2, <5>1 DEF RecvTransferMsg, Z3
          <5>3. \E x \in Value : <<n1, k1, x>> \in transfer_msg'
            BY <3>2, <5>2, Z3
          <5>4. QED
            BY <5>3, Z3
        <4>8. QED
          BY <4>4, <4>6, <4>7, Z3
      <3>3. CASE n1 # n
        <4>1. n1 \in DOMAIN table /\ n1 \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[n1]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n1][k1] = table[n1][k1]
          BY <2>1, <3>3, <4>1, <4>2 DEF RecvTransferMsg
        <4>4. owner'[n1] = owner[n1]
          BY <2>1, <3>3, <4>1 DEF RecvTransferMsg
        <4>5. k1 \in owner[n1] \/ (\E v1 \in Value : <<n1, k1, v1>> \in transfer_msg)
          BY <3>3, <4>3 DEF IndAuto, StrConj_3
        <4>6. CASE k1 \in owner[n1]
          <5>1. k1 \in owner'[n1]
            BY <4>4, <4>6, Z3
          <5>2. k1 \in owner'[n1] \/ (\E x \in Value : <<n1, k1, x>> \in transfer_msg')
            BY <5>1, Z3
          <5>3. QED
            BY <5>2
        <4>7. CASE \E v1 \in Value : <<n1, k1, v1>> \in transfer_msg
          <5>1. PICK v1 \in Value : <<n1, k1, v1>> \in transfer_msg
            BY <4>7
          <5>2. <<n1, k1, v1>> \in transfer_msg'
            BY <2>1, <3>3, <5>1 DEF RecvTransferMsg, Z3
          <5>3. \E x \in Value : <<n1, k1, x>> \in transfer_msg'
            BY <5>2, Z3
          <5>4. QED
            BY <5>3, Z3
        <4>8. QED
          BY <4>5, <4>6, <4>7, Z3
      <3>4. transfer_msg' = transfer_msg \ {<<n, k, v>>}
        BY <2>1 DEF RecvTransferMsg
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4, Z3
    <2>7. StrConj_4'
      <3> SUFFICES ASSUME NEW k1 \in Key,
                         NEW i \in Value,
                         NEW j \in Value,
                         NEW m \in Node,
                         NEW n1 \in Node,
                         <<m, k1, i>> \in transfer_msg',
                         <<n1, k1, j>> \in transfer_msg'
                   PROVE m = n1 /\ i = j
        BY DEF StrConj_4
      <3>1. <<m, k1, i>> \in transfer_msg /\ <<n1, k1, j>> \in transfer_msg
        BY <2>1 DEF RecvTransferMsg, Z3
      <3>2. QED
        BY <3>1 DEF IndAuto, StrConj_4
    <2>8. Safety'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW n2 \in Node,
                         NEW k1 \in Key,
                         NEW v1 \in Value,
                         NEW v2 \in Value,
                         table'[n1][k1] = v1,
                         table'[n2][k1] = v2
                   PROVE n1 = n2 /\ v1 = v2
        BY DEF Safety
      <3>1. v1 # Nil /\ v2 # Nil
        BY NilType
      <3>2. k1 \in owner'[n1] /\ k1 \in owner'[n2]
        <4>1. k1 \in owner'[n1] \/ (\E v3 \in Value : <<n1, k1, v3>> \in transfer_msg')
          BY <2>6, <3>1 DEF StrConj_3, Z3
        <4>2. k1 \in owner'[n2] \/ (\E v3 \in Value : <<n2, k1, v3>> \in transfer_msg')
          BY <2>6, <3>1 DEF StrConj_3, Z3
        <4>3. ~( \E v3 \in Value : <<n1, k1, v3>> \in transfer_msg')
          <5>1. SUFFICES ASSUME \E v3 \in Value : <<n1, k1, v3>> \in transfer_msg'
                         PROVE FALSE
            BY Z3
          <5>2. PICK v3 \in Value : <<n1, k1, v3>> \in transfer_msg'
            BY <5>1
          <5>3. table'[n1][k1] = Nil
            BY <2>5, <5>2 DEF StrConj_2
          <5>4. FALSE
            BY <3>1, <5>3, Z3
          <5>5. QED
            BY <5>4
        <4>4. ~( \E v3 \in Value : <<n2, k1, v3>> \in transfer_msg')
          <5>1. SUFFICES ASSUME \E v3 \in Value : <<n2, k1, v3>> \in transfer_msg'
                         PROVE FALSE
            BY Z3
          <5>2. PICK v3 \in Value : <<n2, k1, v3>> \in transfer_msg'
            BY <5>1
          <5>3. table'[n2][k1] = Nil
            BY <2>5, <5>2 DEF StrConj_2
          <5>4. FALSE
            BY <3>1, <5>3, Z3
          <5>5. QED
            BY <5>4
        <4>5. QED
          BY <4>1, <4>2, <4>3, <4>4, Z3
      <3>3. n1 = n2
        BY <2>3, <3>2 DEF StrConj_0, Z3
      <3>4. v1 = v2
        BY <3>3, Z3
      <3>5. QED
        BY <3>3, <3>4
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>3. CASE \E n \in Node, k \in Key, v \in Value : Put(n, k, v)
    <2>1. PICK n \in Node, k \in Key, v \in Value : Put(n, k, v)
      BY <1>3
    <2>2. TypeOK'
      BY <2>1 DEF IndAuto, TypeOK, Put
    <2>3. StrConj_0'
      BY <2>1 DEF IndAuto, StrConj_0, Put
    <2>4. StrConj_1'
      BY <2>1 DEF IndAuto, StrConj_1, Put
    <2>5. StrConj_2'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW k1 \in Key,
                         NEW v1 \in Value,
                         <<n1, k1, v1>> \in transfer_msg',
                         NEW i \in Node
                   PROVE table'[i][k1] = Nil
        BY DEF StrConj_2
      <3>1. transfer_msg' = transfer_msg
        BY <2>1 DEF Put
      <3>2. CASE i = n /\ k1 = k
        <4>1. k \in owner[n]
          BY <2>1 DEF Put
        <4>2. FALSE
          BY <3>1, <3>2, <4>1 DEF IndAuto, StrConj_1, Z3
        <4>3. QED
          BY <4>2
      <3>3. CASE i = n /\ k1 # k
        <4>1. n \in DOMAIN table
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[n]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n][k1] = table[n][k1]
          BY <2>1, <3>3, <4>1, <4>2 DEF Put
        <4>4. table[n][k1] = Nil
          BY <3>1 DEF IndAuto, StrConj_2
        <4>5. QED
          BY <3>3, <4>3, <4>4, Z3
      <3>4. CASE i # n
        <4>1. i \in DOMAIN table
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[i]
          BY DEF IndAuto, TypeOK
        <4>3. table'[i][k1] = table[i][k1]
          BY <2>1, <3>4, <4>1, <4>2 DEF Put
        <4>4. table[i][k1] = Nil
          BY <3>1 DEF IndAuto, StrConj_2
        <4>5. QED
          BY <3>4, <4>3, <4>4, Z3
      <3>5. QED
        BY <3>2, <3>3, <3>4
    <2>6. StrConj_3'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW k1 \in Key,
                         table'[n1][k1] # Nil
                   PROVE k1 \in owner'[n1] \/ (\E v1 \in Value : <<n1, k1, v1>> \in transfer_msg')
        BY DEF StrConj_3
      <3>1. CASE n1 = n /\ k1 = k
        <4>1. owner'[n] = owner[n]
          BY <2>1 DEF Put
        <4>2. k \in owner[n]
          BY <2>1 DEF Put
        <4>3. QED
          BY <3>1, <4>1, <4>2, Z3
      <3>2. CASE n1 = n /\ k1 # k
        <4>1. n \in DOMAIN table /\ n \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[n]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n][k1] = table[n][k1]
          BY <2>1, <3>2, <4>1, <4>2 DEF Put
        <4>4. owner'[n] = owner[n]
          BY <2>1 DEF Put
        <4>5. k1 \in owner[n] \/ (\E v1 \in Value : <<n, k1, v1>> \in transfer_msg)
          BY <3>2, <4>3 DEF IndAuto, StrConj_3
        <4>6. CASE k1 \in owner[n]
          <5>1. k1 \in owner'[n]
            BY <4>4, <4>6, Z3
          <5>2. k1 \in owner'[n1] \/ (\E x \in Value : <<n1, k1, x>> \in transfer_msg')
            BY <3>2, <5>1, Z3
          <5>3. QED
            BY <5>2
        <4>7. CASE \E v1 \in Value : <<n, k1, v1>> \in transfer_msg
          <5>1. PICK v1 \in Value : <<n, k1, v1>> \in transfer_msg
            BY <4>7
          <5>2. <<n, k1, v1>> \in transfer_msg'
            BY <2>1, <5>1 DEF Put, Z3
          <5>3. \E x \in Value : <<n1, k1, x>> \in transfer_msg'
            BY <3>2, <5>2, Z3
          <5>4. QED
            BY <5>3, Z3
        <4>8. QED
          BY <4>5, <4>6, <4>7, Z3
      <3>3. CASE n1 # n
        <4>1. n1 \in DOMAIN table /\ n1 \in DOMAIN owner
          BY DEF IndAuto, TypeOK
        <4>2. k1 \in DOMAIN table[n1]
          BY DEF IndAuto, TypeOK
        <4>3. table'[n1][k1] = table[n1][k1]
          BY <2>1, <3>3, <4>1, <4>2 DEF Put
        <4>4. owner'[n1] = owner[n1]
          BY <2>1, <3>3 DEF Put
        <4>5. k1 \in owner[n1] \/ (\E v1 \in Value : <<n1, k1, v1>> \in transfer_msg)
          BY <3>3, <4>3 DEF IndAuto, StrConj_3
        <4>6. CASE k1 \in owner[n1]
          <5>1. k1 \in owner'[n1]
            BY <4>4, <4>6, Z3
          <5>2. k1 \in owner'[n1] \/ (\E x \in Value : <<n1, k1, x>> \in transfer_msg')
            BY <5>1, Z3
          <5>3. QED
            BY <5>2
        <4>7. CASE \E v1 \in Value : <<n1, k1, v1>> \in transfer_msg
          <5>1. PICK v1 \in Value : <<n1, k1, v1>> \in transfer_msg
            BY <4>7
          <5>2. <<n1, k1, v1>> \in transfer_msg'
            BY <2>1, <5>1 DEF Put, Z3
          <5>3. \E x \in Value : <<n1, k1, x>> \in transfer_msg'
            BY <5>2, Z3
          <5>4. QED
            BY <5>3, Z3
        <4>8. QED
          BY <4>5, <4>6, <4>7, Z3
      <3>4. transfer_msg' = transfer_msg
        BY <2>1 DEF Put
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4, Z3
    <2>7. StrConj_4'
      BY <2>1 DEF IndAuto, StrConj_4, Put
    <2>8. Safety'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW n2 \in Node,
                         NEW k1 \in Key,
                         NEW v1 \in Value,
                         NEW v2 \in Value,
                         table'[n1][k1] = v1,
                         table'[n2][k1] = v2
                   PROVE n1 = n2 /\ v1 = v2
        BY DEF Safety
      <3>1. v1 # Nil /\ v2 # Nil
        BY NilType
      <3>2. k1 \in owner'[n1] /\ k1 \in owner'[n2]
        <4>1. k1 \in owner'[n1] \/ (\E v3 \in Value : <<n1, k1, v3>> \in transfer_msg')
          BY <2>6, <3>1 DEF StrConj_3, Z3
        <4>2. k1 \in owner'[n2] \/ (\E v3 \in Value : <<n2, k1, v3>> \in transfer_msg')
          BY <2>6, <3>1 DEF StrConj_3, Z3
        <4>3. ~( \E v3 \in Value : <<n1, k1, v3>> \in transfer_msg')
          <5>1. SUFFICES ASSUME \E v3 \in Value : <<n1, k1, v3>> \in transfer_msg'
                         PROVE FALSE
            BY Z3
          <5>2. PICK v3 \in Value : <<n1, k1, v3>> \in transfer_msg'
            BY <5>1
          <5>3. table'[n1][k1] = Nil
            BY <2>5, <5>2 DEF StrConj_2
          <5>4. FALSE
            BY <3>1, <5>3, Z3
          <5>5. QED
            BY <5>4
        <4>4. ~( \E v3 \in Value : <<n2, k1, v3>> \in transfer_msg')
          <5>1. SUFFICES ASSUME \E v3 \in Value : <<n2, k1, v3>> \in transfer_msg'
                         PROVE FALSE
            BY Z3
          <5>2. PICK v3 \in Value : <<n2, k1, v3>> \in transfer_msg'
            BY <5>1
          <5>3. table'[n2][k1] = Nil
            BY <2>5, <5>2 DEF StrConj_2
          <5>4. FALSE
            BY <3>1, <5>3, Z3
          <5>5. QED
            BY <5>4
        <4>5. QED
          BY <4>1, <4>2, <4>3, <4>4, Z3
      <3>3. n1 = n2
        BY <2>3, <3>2 DEF StrConj_0, Z3
      <3>4. v1 = v2
        BY <3>3, Z3
      <3>5. QED
        BY <3>3, <3>4
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF Next

====
