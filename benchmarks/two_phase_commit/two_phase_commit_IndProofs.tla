---- MODULE two_phase_commit_IndProofs ----
EXTENDS two_phase_commit, TLAPS

\* I3DP result source:
\* outputs/benchmarks/two_phase_commit.out
\* Proof uses TypeOK.

StrConj_0 ==
  go_commit # {} => go_abort = {}

StrConj_1 ==
  go_abort # {} => abort_flag = TRUE

StrConj_2 ==
  go_commit # {} => \A n \in Node : n \in vote_yes

StrConj_3 ==
  \A n \in Node : n \in vote_no => abort_flag = TRUE

StrConj_4 ==
  \A n \in Node : ~(n \in vote_yes /\ n \in vote_no)

StrConj_5 ==
  \A n \in Node : n \notin alive => abort_flag = TRUE

StrConj_6 ==
  \A n \in Node : n \in decide_commit => n \in go_commit

StrConj_7 ==
  \A n \in Node : (n \in decide_abort) => (n \in go_abort \/ n \in vote_no)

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
  <1>1. CASE \E n \in Node : Vote1(n)
    <2>1. PICK n \in Node : Vote1(n)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Vote1
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, Vote1
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, Vote1
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, Vote1
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, Vote1
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, Vote1
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, Vote1
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, Vote1
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, Vote1
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, Vote1
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>2. CASE \E n \in Node : Vote2(n)
    <2>1. PICK n \in Node : Vote2(n)
      BY <1>2
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Vote2
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, Vote2
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, Vote2
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, Vote2
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, Vote2
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, Vote2
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, Vote2
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, Vote2
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, Vote2
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, Vote2
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>3. CASE \E n \in Node : Fail(n)
    <2>1. PICK n \in Node : Fail(n)
      BY <1>3
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Fail
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, Fail
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, Fail
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, Fail
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, Fail
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, Fail
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, Fail
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, Fail
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, Fail
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, Fail
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>4. CASE Go1
    <2>1. Go1
      BY <1>4
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Go1
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, Go1
    <2>4. StrConj_0'
      <3>1. go_commit' = Node
        BY <2>1 DEF Go1
      <3>2. go_abort' = go_abort
        BY <2>1 DEF Go1
      <3>3. go_abort = {}
        BY <2>1, Z3 DEF IndAuto, TypeOK, Go1
      <3>4. go_commit' # {} => go_abort' = {}
        BY <3>1, <3>2, <3>3, Z3
      <3>5. QED
        BY <3>4 DEF StrConj_0
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, Go1
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, Go1
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, TypeOK, Go1
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, Go1
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, Go1
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, Go1
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, Go1
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>5. CASE Go2
    <2>1. Go2
      BY <1>5
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Go2
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, Go2
    <2>4. StrConj_0'
      <3>1. go_commit' = go_commit
        BY <2>1 DEF Go2
      <3>2. go_commit = {}
        BY <2>1, Z3 DEF IndAuto, TypeOK, Go2
      <3>3. go_commit' # {} => go_abort' = {}
        BY <2>1, <3>1, <3>2 DEF Go2, Z3
      <3>4. QED
        BY <3>3 DEF StrConj_0
    <2>5. StrConj_1'
      <3>1. go_abort' = Node
        BY <2>1 DEF Go2
      <3>2. \E n \in Node : n \in vote_no \/ n \notin alive
        BY <2>1 DEF Go2
      <3>3. abort_flag = TRUE
        BY <3>2 DEF IndAuto, StrConj_3, StrConj_5
      <3>4. abort_flag' = abort_flag
        BY <2>1 DEF Go2
      <3>5. QED
        BY <3>1, <3>3, <3>4 DEF StrConj_1
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, StrConj_2, StrConj_6, Go2
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, Go2
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, Go2
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, Go2
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, Go2
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, Go2
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>6. CASE \E n \in Node : Commit(n)
    <2>1. PICK n \in Node : Commit(n)
      BY <1>6
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Commit
    <2>3. Safety'
      <3>1. \A i, j \in Node : i \in decide_commit' => j \notin decide_abort' /\ j \in vote_yes'
        <4> SUFFICES ASSUME NEW i \in Node,
                           NEW j \in Node,
                           i \in decide_commit'
                     PROVE j \notin decide_abort' /\ j \in vote_yes'
          OBVIOUS
        <4>1. decide_abort' = decide_abort
          BY <2>1 DEF Commit
        <4>2. vote_yes' = vote_yes
          BY <2>1 DEF Commit
        <4>3. CASE i = n
          <5>1. n \in go_commit
            BY <2>1 DEF Commit
          <5>2. go_abort = {}
            BY <5>1 DEF IndAuto, StrConj_0, Z3
          <5>3. \A x \in Node : x \in vote_yes
            BY <5>1 DEF IndAuto, StrConj_2
          <5>4. j \notin decide_abort
            <6>1. SUFFICES ASSUME j \in decide_abort
                           PROVE FALSE
              BY Z3
            <6>2. j \in vote_no \/ j \in go_abort
              BY <6>1 DEF IndAuto, StrConj_7
            <6>3. CASE j \in vote_no
              <7>1. j \in vote_yes
                BY <5>3
              <7>2. FALSE
                BY <6>3, <7>1 DEF IndAuto, StrConj_4
              <7>3. QED
                BY <7>2
            <6>4. CASE j \in go_abort
              <7>1. FALSE
                BY <5>2, <6>4, Z3
              <7>2. QED
                BY <7>1
            <6>5. QED
              BY <6>2, <6>3, <6>4
          <5>5. j \notin decide_abort'
            BY <5>4, <4>1
          <5>6. j \in vote_yes'
            BY <5>3, <4>2
          <5>7. QED
            BY <5>5, <5>6
        <4>4. CASE i # n
          <5>1. decide_commit' = decide_commit \cup {n}
            BY <2>1 DEF Commit
          <5>2. i \in decide_commit
            BY <4>4, <5>1, Z3
          <5>3. j \notin decide_abort /\ j \in vote_yes
            BY <5>2 DEF IndAuto, Safety
          <5>4. j \notin decide_abort'
            BY <5>3, <4>1
          <5>5. j \in vote_yes'
            BY <5>3, <4>2
          <5>6. QED
            BY <5>4, <5>5
        <4>5. QED
          BY <4>3, <4>4
      <3>2. \A i, j \in Node : i \in decide_abort' => abort_flag'
        <4> SUFFICES ASSUME NEW i \in Node,
                           NEW j \in Node,
                           i \in decide_abort'
                     PROVE abort_flag'
          OBVIOUS
        <4>1. decide_abort' = decide_abort
          BY <2>1 DEF Commit
        <4>2. abort_flag' = abort_flag
          BY <2>1 DEF Commit
        <4>3. i \in decide_abort
          BY <4>1, Z3
        <4>4. abort_flag
          BY <4>3 DEF IndAuto, Safety
        <4>5. QED
          BY <4>2, <4>4
      <3>3. QED
        BY <3>1, <3>2 DEF Safety
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, Commit
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, Commit
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, Commit
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, Commit
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, Commit
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, Commit
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, Commit
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_7, Commit
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>7. CASE \E n \in Node : Abort(n)
    <2>1. PICK n \in Node : Abort(n)
      BY <1>7
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Abort
    <2>3. Safety'
      <3>1. \A i, j \in Node : i \in decide_commit' => j \notin decide_abort' /\ j \in vote_yes'
        <4> SUFFICES ASSUME NEW i \in Node,
                           NEW j \in Node,
                           i \in decide_commit'
                     PROVE j \notin decide_abort' /\ j \in vote_yes'
          OBVIOUS
        <4>1. decide_commit' = decide_commit
          BY <2>1 DEF Abort
        <4>2. i \in decide_commit
          BY <4>1, Z3
        <4>3. decide_abort' = decide_abort \cup {n}
          BY <2>1 DEF Abort
        <4>4. vote_yes' = vote_yes
          BY <2>1 DEF Abort
        <4>5. \A x \in Node : x \notin decide_abort
          BY <4>2 DEF IndAuto, Safety
        <4>6. \A x \in Node : x \in vote_yes
          BY <4>2 DEF IndAuto, Safety
        <4>7. n \in go_abort
          BY <2>1 DEF Abort
        <4>8. i \in go_commit
          BY <4>2 DEF IndAuto, StrConj_6
        <4>9. go_abort = {}
          BY <4>8 DEF IndAuto, StrConj_0, Z3
        <4>10. j # n
          <5>1. SUFFICES ASSUME j = n
                         PROVE FALSE
            BY Z3
          <5>2. FALSE
            BY <4>7, <4>9, Z3
          <5>3. QED
            BY <5>2
        <4>11. j \notin decide_abort'
          BY <4>3, <4>5, <4>10, Z3
        <4>12. j \in vote_yes'
          BY <4>4, <4>6
        <4>13. QED
          BY <4>11, <4>12
      <3>2. \A i, j \in Node : i \in decide_abort' => abort_flag'
        <4> SUFFICES ASSUME NEW i \in Node,
                           NEW j \in Node,
                           i \in decide_abort'
                     PROVE abort_flag'
          OBVIOUS
        <4>1. decide_abort' = decide_abort \cup {n}
          BY <2>1 DEF Abort
        <4>2. abort_flag' = abort_flag
          BY <2>1 DEF Abort
        <4>3. CASE i = n
          <5>1. n \in go_abort
            BY <2>1 DEF Abort
          <5>2. go_abort # {}
            BY <5>1, Z3
          <5>3. abort_flag = TRUE
            BY <5>2 DEF IndAuto, StrConj_1
          <5>4. QED
            BY <5>3, <4>2
        <4>4. CASE i # n
          <5>1. i \in decide_abort
            BY <4>1, <4>4, Z3
          <5>2. abort_flag
            BY <5>1 DEF IndAuto, Safety
          <5>3. QED
            BY <5>2, <4>2
        <4>5. QED
          BY <4>3, <4>4
      <3>3. QED
        BY <3>1, <3>2 DEF Safety
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, Abort
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, Abort
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, Abort
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, Abort
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, Abort
    <2>9. StrConj_5'
      BY <2>1, Z3 DEF IndAuto, StrConj_5, Abort
    <2>10. StrConj_6'
      BY <2>1, Z3 DEF IndAuto, StrConj_6, Abort
    <2>11. StrConj_7'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, StrConj_7, Abort
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto

  <1>8. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next

====
