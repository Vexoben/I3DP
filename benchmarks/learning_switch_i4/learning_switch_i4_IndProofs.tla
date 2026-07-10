---- MODULE learning_switch_i4_IndProofs ----
EXTENDS TLC, Naturals, FiniteSets, TLAPS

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

vars == <<pending, src, dst, link, route_dom, route_tc>>

NewPacket(p) ==
    /\ pending' = pending \cup {<<p, src[p], src[p]>>}
    /\ UNCHANGED <<src, dst, link, route_dom, route_tc>>

Flood(p, sw0, sw1) ==
    /\ <<p, sw0, sw1>> \in pending
    /\ <<dst[p], sw1>> \notin route_dom
    /\ LET cond1 == (<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1)
           cond2 == dst[p] # sw1 IN
           /\ route_dom' = IF cond1 THEN route_dom \cup {<<src[p], sw1>>} ELSE route_dom
           /\ route_tc' = IF cond1
                THEN ((route_tc \ ({src[p]} \X Node \X Node)) \cup
                         {<<pa, x, y>> \in ({src[p]} \X Node \X Node) :
                             \/ <<pa, x, y>> \in route_tc
                             \/ (<<pa, x, sw1>> \in route_tc /\ <<pa, sw0, y>> \in route_tc)})
                ELSE route_tc
           /\ pending' = IF cond2
                THEN ((pending \ ({p} \X {sw1} \X Node)) \cup
                         {<<pa, sw1a, y>> \in ({p} \X {sw1} \X Node) : <<sw1a, y>> \in link /\ y # sw0})
                ELSE pending
    /\ UNCHANGED <<src, dst, link>>

Route(p, sw0, sw1, sw2) ==
    /\ <<p, sw0, sw1>> \in pending
    /\ <<dst[p], sw1>> \in route_dom
    /\ <<dst[p], sw1, sw2>> \in route_tc
    /\ sw1 # sw2
    /\ \A z \in Node : (<<dst[p], sw1, z>> \in route_tc /\ sw1 # z) => (<<dst[p], sw2, z>> \in route_tc)
    /\ LET cond1 == (<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1)
           cond2 == dst[p] # sw1 IN
           /\ route_dom' = IF cond1 THEN route_dom \cup {<<src[p], sw1>>} ELSE route_dom
           /\ route_tc' = IF cond1
                THEN ((route_tc \ ({src[p]} \X Node \X Node)) \cup
                         {<<pa, x, y>> \in ({src[p]} \X Node \X Node) :
                             \/ <<pa, x, y>> \in route_tc
                             \/ (<<pa, x, sw1>> \in route_tc /\ <<pa, sw0, y>> \in route_tc)})
                ELSE route_tc
           /\ pending' = IF cond2 THEN pending \cup {<<p, sw1, sw2>>} ELSE pending
    /\ UNCHANGED <<src, dst, link>>

Next ==
    \/ \E p \in Packet : NewPacket(p)
    \/ \E p \in Packet, sw0, sw1 \in Node : Flood(p, sw0, sw1)
    \/ \E p \in Packet, sw0, sw1, sw2 \in Node : Route(p, sw0, sw1, sw2)

Init ==
    /\ route_dom = {}
    /\ route_tc = {<<n, x, y>> \in Node \X Node \X Node : x = y}
    /\ pending = {}
    /\ src \in [Packet -> Node]
    /\ dst \in [Packet -> Node]
    /\ link \in SUBSET (Node \X Node)
    /\ \A x \in Node : <<x, x>> \notin link
    /\ \A x, y \in Node : <<x, y>> \in link => <<y, x>> \in link

Safety ==
    \A n, x, y, z \in Node :
        /\ <<n, x, x>> \in route_tc
        /\ (<<n, x, y>> \in route_tc /\ <<n, y, z>> \in route_tc) => <<n, x, z>> \in route_tc
        /\ (<<n, x, y>> \in route_tc /\ <<n, y, x>> \in route_tc) => (x = y)
        /\ (<<n, x, y>> \in route_tc /\ <<n, x, z>> \in route_tc) => (<<n, y, z>> \in route_tc \/ <<n, z, y>> \in route_tc)

TypeOK ==
    /\ route_dom \in SUBSET (Node \X Node)
    /\ route_tc \in SUBSET (Node \X Node \X Node)
    /\ pending \in SUBSET (Packet \X Node \X Node)
    /\ src \in [Packet -> Node]
    /\ dst \in [Packet -> Node]
    /\ link \in SUBSET (Node \X Node)

\* I3DP result source:
\* outputs/benchmarks/learning_switch_i4.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A x \in Node : <<x, x>> \notin link

StrConj_1 ==
  \A n \in Node : <<n, n>> \notin route_dom

StrConj_2 ==
  \A x, y \in Node : <<x, y>> \in link => <<y, x>> \in link

StrConj_3 ==
  \A n, x \in Node : <<n, x>> \in route_dom => <<n, x, n>> \in route_tc

StrConj_4 ==
  \A n, x, y \in Node : (<<n, x, y>> \in route_tc /\ x # y) => <<n, x>> \in route_dom

StrConj_5 ==
  \A p \in Packet, x, y \in Node : (<<p, x, y>> \in pending /\ x # y) => <<x, y>> \in link

StrConj_6 ==
  \A p \in Packet, x, y \in Node : (<<p, x, y>> \in pending /\ x # src[p]) => <<src[p], x>> \in route_dom

StrConj_7 ==
  \A n, x, y \in Node :
    (<<n, x, y>> \in route_tc /\ x # y) =>
      (<<x, y>> \in link \/ \E z \in Node : <<n, x, z>> \in route_tc /\ z # x /\ z # y /\ <<n, z, y>> \in route_tc)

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

LEMMA PendingSourceTc ==
  ASSUME IndAuto,
         NEW p \in Packet,
         NEW x \in Node,
         NEW y \in Node,
         <<p, x, y>> \in pending
  PROVE <<src[p], x, src[p]>> \in route_tc
<1>1. src[p] \in Node
  BY DEF IndAuto, TypeOK
<1>2. CASE x = src[p]
  <2>1. <<src[p], x, x>> \in route_tc
    BY <1>1 DEF IndAuto, Safety
  <2>2. QED
    BY <1>2, <2>1, Z3
<1>3. CASE x # src[p]
  <2>1. <<src[p], x>> \in route_dom
    BY <1>3 DEF IndAuto, StrConj_6
  <2>2. <<src[p], x, src[p]>> \in route_tc
    BY <1>1, <2>1 DEF IndAuto, StrConj_3
  <2>3. QED
    BY <2>2
<1>4. QED
  BY <1>2, <1>3

LEMMA RouteAddsDirectLink ==
  ASSUME IndAuto,
         NEW p \in Packet,
         NEW sw0 \in Node,
         NEW sw1 \in Node,
         NEW sw2 \in Node,
         Route(p, sw0, sw1, sw2)
  PROVE <<sw1, sw2>> \in link
<1>1. dst[p] \in Node
  BY DEF IndAuto, TypeOK
<1>2. <<dst[p], sw1, sw2>> \in route_tc /\ sw1 # sw2
  BY DEF Route
<1>3. <<sw1, sw2>> \in link \/
      (\E z \in Node : <<dst[p], sw1, z>> \in route_tc /\ z # sw1 /\ z # sw2 /\ <<dst[p], z, sw2>> \in route_tc)
  BY <1>1, <1>2 DEF IndAuto, StrConj_7
<1>4. CASE <<sw1, sw2>> \in link
  BY <1>4
<1>5. CASE ~ (<<sw1, sw2>> \in link)
  <2>1. PICK z \in Node : <<dst[p], sw1, z>> \in route_tc /\ z # sw1 /\ z # sw2 /\ <<dst[p], z, sw2>> \in route_tc
    BY <1>3, <1>5
  <2>2. <<dst[p], sw2, z>> \in route_tc
    BY <2>1 DEF Route
  <2>3. z = sw2
    BY <1>1, <2>1, <2>2 DEF IndAuto, Safety
  <2>4. FALSE
    BY <2>1, <2>3
  <2>5. QED
    BY <2>4
<1>6. QED
  BY <1>4, <1>5

LEMMA NoOldNontrivialOutEdge ==
  ASSUME IndAuto,
         NEW n \in Node,
         NEW x \in Node,
         NEW y \in Node,
         <<n, x>> \notin route_dom,
         <<n, x, y>> \in route_tc
  PROVE y = x
<1>1. CASE y = x
  BY <1>1
<1>2. CASE y # x
  <2>1. <<n, x>> \in route_dom
    BY <1>2 DEF IndAuto, StrConj_4
  <2>2. FALSE
    BY <2>1, Z3
  <2>3. QED
    BY <2>2
<1>3. QED
  BY <1>1, <1>2

THEOREM Init => IndAuto
  BY DEF Init, IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2,
    StrConj_3, StrConj_4, StrConj_5, StrConj_6, StrConj_7

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E p \in Packet : NewPacket(p)
    BY <1>1 DEF IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, StrConj_2,
      StrConj_3, StrConj_4, StrConj_5, StrConj_6, StrConj_7, NewPacket
  <1>2. CASE \E p \in Packet, sw0, sw1 \in Node : Flood(p, sw0, sw1)
    <2>1. PICK p \in Packet, sw0 \in Node, sw1 \in Node : Flood(p, sw0, sw1)
      BY <1>2
    <2>1a. route_dom' = IF ((<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1))
                        THEN route_dom \cup {<<src[p], sw1>>}
                        ELSE route_dom
      BY <2>1 DEF Flood
    <2>1b. route_tc' = IF ((<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1))
                       THEN ((route_tc \ ({src[p]} \X Node \X Node)) \cup
                               {<<pa, x, y>> \in ({src[p]} \X Node \X Node) :
                                   \/ <<pa, x, y>> \in route_tc
                                   \/ (<<pa, x, sw1>> \in route_tc /\ <<pa, sw0, y>> \in route_tc)})
                       ELSE route_tc
      BY <2>1 DEF Flood
    <2>2. TypeOK'
      BY <2>1 DEF IndAuto, TypeOK, Flood
    <2>3. Safety'
      <3>1. CASE ~((<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1))
        <4>1. route_tc' = route_tc
          BY <2>1b, <3>1, Z3
        <4>2. QED
          BY <4>1 DEF IndAuto, Safety
      <3>2. CASE (<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1)
        <4>0. \A y \in Node : <<src[p], sw1, y>> \in route_tc => y = sw1
          <5> SUFFICES ASSUME NEW y \in Node,
                             <<src[p], sw1, y>> \in route_tc
                       PROVE y = sw1
            OBVIOUS
          <5>1. <<src[p], sw1>> \notin route_dom
            BY <3>2, Z3
          <5>2. CASE y = sw1
            BY <5>2
          <5>3. CASE y # sw1
            <6>1. src[p] \in Node
              BY DEF IndAuto, TypeOK
            <6>2. <<src[p], sw1, y>> \in route_tc /\ sw1 # y
              BY <5>3, Z3
            <6>3. <<src[p], sw1>> \in route_dom
              BY <2>1, <6>1, <6>2 DEF IndAuto, StrConj_4
            <6>4. FALSE
              BY <5>1, <6>3, Z3
            <6>5. QED
              BY <6>4
          <5>4. QED
            BY <5>2, <5>3
        <4>0a. \A n, u, v \in Node :
                 (<<n, u, v>> \in route_tc' /\ <<n, u, v>> \notin route_tc) =>
                   (n = src[p] /\ <<src[p], u, sw1>> \in route_tc /\ <<src[p], sw0, v>> \in route_tc)
          BY <2>1b, <3>2, Z3
        <4>0b. \A u \in Node :
                 (<<src[p], u, sw1>> \in route_tc /\ u # sw1) => <<src[p], u>> \in route_dom
          <5> SUFFICES ASSUME NEW u \in Node,
                             <<src[p], u, sw1>> \in route_tc,
                             u # sw1
                       PROVE <<src[p], u>> \in route_dom
            OBVIOUS
          <5>1. src[p] \in Node
            BY DEF IndAuto, TypeOK
          <5>2. QED
            BY <2>1, <5>1 DEF IndAuto, StrConj_4
        <4>0c. \A u \in Node : <<src[p], u, sw1>> \in route_tc => u = sw1
          <5> SUFFICES ASSUME NEW u \in Node,
                             <<src[p], u, sw1>> \in route_tc
                       PROVE u = sw1
            OBVIOUS
          <5>1. CASE u = sw1
            BY <5>1
          <5>2. CASE u # sw1
            <6>1. src[p] \in Node
              BY DEF IndAuto, TypeOK
            <6>2. <<src[p], u>> \in route_dom
              BY <2>1, <5>2, <6>1 DEF IndAuto, StrConj_4
            <6>3. <<src[p], u, src[p]>> \in route_tc
              BY <6>1, <6>2 DEF IndAuto, StrConj_3
            <6>4. <<src[p], sw1, src[p]>> \in route_tc \/ <<src[p], src[p], sw1>> \in route_tc
              BY <2>1, <5>2, <6>1, <6>3 DEF IndAuto, Safety
            <6>5. CASE <<src[p], sw1, src[p]>> \in route_tc
              <7>1. <<src[p], sw1>> \in route_dom
                BY <2>1, <3>2, <6>1, <6>5 DEF IndAuto, StrConj_4
              <7>2. FALSE
                BY <3>2, <7>1, Z3
              <7>3. QED
                BY <7>2
            <6>6. CASE <<src[p], src[p], sw1>> \in route_tc
              <7>1. <<src[p], src[p]>> \in route_dom
                BY <2>1, <3>2, <6>1, <6>6 DEF IndAuto, StrConj_4
              <7>2. FALSE
                BY <6>1, <7>1 DEF IndAuto, StrConj_1
              <7>3. QED
                BY <7>2
            <6>7. QED
              BY <6>4, <6>5, <6>6
          <5>3. QED
            BY <5>1, <5>2
        <4>1. \A n, x \in Node : <<n, x, x>> \in route_tc'
          BY <2>1b, SMT DEF IndAuto, Safety, Flood
        <4>2. \A n, x, y, z \in Node :
                (<<n, x, y>> \in route_tc' /\ <<n, y, z>> \in route_tc') => <<n, x, z>> \in route_tc'
          BY <2>1b, SMT DEF IndAuto, Safety, Flood
        <4>3. \A n, x, y \in Node :
                (<<n, x, y>> \in route_tc' /\ <<n, y, x>> \in route_tc') => (x = y)
          <5> SUFFICES ASSUME NEW n \in Node,
                             NEW x \in Node,
                             NEW y \in Node,
                             <<n, x, y>> \in route_tc',
                             <<n, y, x>> \in route_tc'
                       PROVE x = y
            OBVIOUS
          <5>1. CASE x = y
            BY <5>1
          <5>2. CASE x # y
            <6>1. CASE <<n, x, y>> \in route_tc /\ <<n, y, x>> \in route_tc
              <7>1. FALSE
                BY <5>2, <6>1 DEF IndAuto, Safety
              <7>2. QED
                BY <7>1
            <6>2. CASE <<n, x, y>> \notin route_tc /\ <<n, y, x>> \in route_tc
              <7>1. n = src[p] /\ <<src[p], x, sw1>> \in route_tc /\ <<src[p], sw0, y>> \in route_tc
                BY <2>1b, <3>2, <6>2, Z3
              <7>2. x = sw1
                BY <4>0c, <7>1, Z3
              <7>3. <<src[p], y, sw1>> \in route_tc
                BY <6>2, <7>1, <7>2, Z3
              <7>4. y = sw1
                BY <4>0c, <7>3, Z3
              <7>5. FALSE
                BY <5>2, <7>2, <7>4
              <7>6. QED
                BY <7>5
            <6>3. CASE <<n, x, y>> \in route_tc /\ <<n, y, x>> \notin route_tc
              <7>1. n = src[p] /\ <<src[p], y, sw1>> \in route_tc /\ <<src[p], sw0, x>> \in route_tc
                BY <2>1b, <3>2, <6>3, Z3
              <7>2. y = sw1
                BY <4>0c, <7>1, Z3
              <7>3. <<src[p], x, sw1>> \in route_tc
                BY <6>3, <7>1, <7>2, Z3
              <7>4. x = sw1
                BY <4>0c, <7>3, Z3
              <7>5. FALSE
                BY <5>2, <7>2, <7>4
              <7>6. QED
                BY <7>5
            <6>4. CASE <<n, x, y>> \notin route_tc /\ <<n, y, x>> \notin route_tc
              <7>1. n = src[p] /\ <<src[p], x, sw1>> \in route_tc /\ <<src[p], sw0, y>> \in route_tc
                BY <2>1b, <3>2, <6>4, Z3
              <7>2. n = src[p] /\ <<src[p], y, sw1>> \in route_tc /\ <<src[p], sw0, x>> \in route_tc
                BY <2>1b, <3>2, <6>4, Z3
              <7>3. x = sw1
                BY <4>0c, <7>1, Z3
              <7>4. y = sw1
                BY <4>0c, <7>2, Z3
              <7>5. FALSE
                BY <5>2, <7>3, <7>4
              <7>6. QED
                BY <7>5
            <6>5. QED
              BY <6>1, <6>2, <6>3, <6>4
          <5>3. QED
            BY <5>1, <5>2
        <4>4. \A n, x, y, z \in Node :
                (<<n, x, y>> \in route_tc' /\ <<n, x, z>> \in route_tc') =>
                  (<<n, y, z>> \in route_tc' \/ <<n, z, y>> \in route_tc')
          BY <2>1b, <4>0, <4>0a, SMT DEF IndAuto, Safety, Flood
        <4>5. QED
          BY <4>1, <4>2, <4>3, <4>4 DEF Safety
      <3>3. QED
        BY <3>1, <3>2
    <2>4. StrConj_0'
      BY <2>1 DEF IndAuto, StrConj_0, Flood
    <2>5. StrConj_1'
      BY <2>1a, SMT DEF IndAuto, StrConj_1, Flood
    <2>6. StrConj_2'
      BY <2>1 DEF IndAuto, StrConj_2, Flood
    <2>7. StrConj_3'
      <3> SUFFICES ASSUME NEW n \in Node,
                         NEW x \in Node,
                         <<n, x>> \in route_dom'
                   PROVE <<n, x, n>> \in route_tc'
        BY DEF StrConj_3
      <3>1. CASE <<n, x>> \in route_dom
        <4>1. <<n, x, n>> \in route_tc
          BY <3>1 DEF IndAuto, StrConj_3
        <4>2. QED
          BY <2>1b, <4>1, Z3
      <3>2. CASE <<n, x>> \notin route_dom
        <4>1. n = src[p] /\ x = sw1
          BY <2>1a, <3>2, Z3
        <4>2. <<p, sw0, sw1>> \in pending
          BY <2>1 DEF Flood
        <4>3. <<src[p], sw0, src[p]>> \in route_tc
          BY PendingSourceTc, <2>1, <4>2 DEF IndAuto
        <4>4. src[p] \in Node
          BY DEF IndAuto, TypeOK
        <4>5. <<src[p], sw1, sw1>> \in route_tc
          BY <4>4 DEF IndAuto, Safety
        <4>6. (<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1)
          BY <2>1a, <3>2, <4>1, Z3
        <4>7. <<src[p], sw1, src[p]>> \in
              {<<pa, u, v>> \in ({src[p]} \X Node \X Node) :
                  \/ <<pa, u, v>> \in route_tc
                  \/ (<<pa, u, sw1>> \in route_tc /\ <<pa, sw0, v>> \in route_tc)}
          BY <4>3, <4>4, <4>5, Z3
        <4>8. <<src[p], sw1, src[p]>> \in route_tc'
          BY <2>1b, <4>6, <4>7, Z3
        <4>9. QED
          BY <4>1, <4>8, Z3
      <3>3. QED
        BY <3>1, <3>2
    <2>8. StrConj_4'
      BY <2>1a, <2>1b, SMT DEF IndAuto, Safety, StrConj_4, StrConj_6, Flood
    <2>9. StrConj_5'
      BY <2>1 DEF IndAuto, StrConj_5, Flood
    <2>10. StrConj_6'
      <3> SUFFICES ASSUME NEW q \in Packet,
                         NEW x \in Node,
                         NEW y \in Node,
                         <<q, x, y>> \in pending',
                         x # src'[q]
                   PROVE <<src'[q], x>> \in route_dom'
        BY DEF StrConj_6
      <3>1. src' = src
        BY <2>1 DEF Flood
      <3>2. CASE <<q, x, y>> \in pending
        <4>1. x # src[q]
          BY <3>1, <3>2, Z3
        <4>2. <<src[q], x>> \in route_dom
          BY <3>2, <4>1 DEF IndAuto, StrConj_6
        <4>3. <<src[q], x>> \in route_dom'
          BY <2>1a, <4>2, Z3
        <4>4. QED
          BY <3>1, <4>3, Z3
      <3>3. CASE <<q, x, y>> \notin pending
        <4>1. q = p /\ x = sw1 /\ <<sw1, y>> \in link /\ y # sw0
          BY <2>1, <3>3 DEF Flood, Z3
        <4>2. <<src[p], sw1>> \in route_dom'
          BY <2>1a, <3>1, <4>1, Z3
        <4>3. QED
          BY <3>1, <4>1, <4>2, Z3
      <3>4. QED
        BY <3>2, <3>3
    <2>11. StrConj_7'
      <3> SUFFICES ASSUME NEW n \in Node,
                         NEW x \in Node,
                         NEW y \in Node,
                         <<n, x, y>> \in route_tc',
                         x # y
                   PROVE <<x, y>> \in link' \/
                         (\E z \in Node : <<n, x, z>> \in route_tc' /\ z # x /\ z # y /\ <<n, z, y>> \in route_tc')
        BY DEF StrConj_7
      <3>1. link' = link
        BY <2>1 DEF Flood
      <3>2. CASE ~((<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1))
        <4>1. route_tc' = route_tc
          BY <2>1b, <3>2, Z3
        <4>2. <<x, y>> \in link \/
              (\E z \in Node : <<n, x, z>> \in route_tc /\ z # x /\ z # y /\ <<n, z, y>> \in route_tc)
          BY <4>1 DEF IndAuto, StrConj_7
        <4>3. QED
          BY <3>1, <4>1, <4>2, Z3
      <3>3. CASE (<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1)
        <4>1. CASE <<n, x, y>> \in route_tc
          <5>1. <<x, y>> \in link \/
                (\E z \in Node : <<n, x, z>> \in route_tc /\ z # x /\ z # y /\ <<n, z, y>> \in route_tc)
            BY <4>1 DEF IndAuto, StrConj_7
          <5>2. QED
            BY <3>1, <2>1b, <3>3, <5>1, Z3
        <4>2. CASE <<n, x, y>> \notin route_tc
          <5>1. n = src[p] /\ <<src[p], x, sw1>> \in route_tc /\ <<src[p], sw0, y>> \in route_tc
            BY <2>1b, <3>3, <4>2, Z3
          <5>2. src[p] \in Node
            BY DEF IndAuto, TypeOK
          <5>3. <<src[p], sw0, sw0>> \in route_tc
            BY <5>2, <2>1 DEF IndAuto, Safety
          <5>4. <<src[p], sw1, sw1>> \in route_tc
            BY <5>2, <2>1 DEF IndAuto, Safety
          <5>5. CASE x = sw1
            <6>1. CASE y = sw0
              <7>1. <<p, sw0, sw1>> \in pending
                BY <2>1 DEF Flood
              <7>2. sw0 # sw1
                BY <5>5, <6>1, Z3
              <7>3. <<sw0, sw1>> \in link
                BY <7>1, <7>2 DEF IndAuto, StrConj_5
              <7>4. <<sw1, sw0>> \in link
                BY <7>3 DEF IndAuto, StrConj_2
              <7>5. <<x, y>> \in link'
                BY <3>1, <5>5, <6>1, <7>4, Z3
              <7>6. QED
                BY <7>5, Z3
            <6>2. CASE y # sw0
              <7>1. sw0 # sw1
                <8>1. CASE sw0 = sw1
                  <9>1. y = sw1
                    BY NoOldNontrivialOutEdge, <3>3, <5>1, <8>1 DEF IndAuto
                  <9>2. FALSE
                    BY <6>2, <8>1, <9>1
                  <9>3. QED
                    BY <9>2
                <8>2. CASE sw0 # sw1
                  BY <8>2
                <8>3. QED
                  BY <8>1, <8>2
              <7>2. <<src[p], sw1, sw0>> \in route_tc'
                BY <2>1b, <3>3, <5>3, <5>4, Z3
              <7>3. <<src[p], sw0, y>> \in route_tc'
                BY <2>1b, <3>3, <5>1, Z3
              <7>4. QED
                BY <3>1, <5>1, <5>5, <6>2, <7>1, <7>2, <7>3, Z3
            <6>3. QED
              BY <6>1, <6>2
          <5>6. CASE x # sw1
            <6>1. CASE y = sw1
              <7>1. <<x, sw1>> \in link \/
                    (\E z \in Node : <<src[p], x, z>> \in route_tc /\ z # x /\ z # sw1 /\ <<src[p], z, sw1>> \in route_tc)
                BY <5>1, <5>6, <6>1 DEF IndAuto, StrConj_7
              <7>2. QED
                BY <3>1, <2>1b, <3>3, <5>1, <6>1, <7>1, Z3
            <6>2. CASE y # sw1
              <7>1. <<src[p], x, sw1>> \in route_tc'
                BY <2>1b, <3>3, <5>1, Z3
              <7>2. <<src[p], sw1, y>> \in route_tc'
                BY <2>1b, <3>3, <5>1, <5>4, Z3
              <7>3. QED
                BY <3>1, <5>1, <5>6, <6>2, <7>1, <7>2, Z3
            <6>3. QED
              BY <6>1, <6>2
          <5>7. QED
            BY <5>5, <5>6
        <4>3. QED
          BY <4>1, <4>2
      <3>4. QED
        BY <3>2, <3>3
    <2>12. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
        DEF IndAuto
  <1>3. CASE \E p \in Packet, sw0, sw1, sw2 \in Node : Route(p, sw0, sw1, sw2)
    <2>1. PICK p \in Packet, sw0 \in Node, sw1 \in Node, sw2 \in Node :
            Route(p, sw0, sw1, sw2)
      BY <1>3
    <2>1a. route_dom' = IF ((<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1))
                        THEN route_dom \cup {<<src[p], sw1>>}
                        ELSE route_dom
      BY <2>1 DEF Route
    <2>1b. route_tc' = IF ((<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1))
                       THEN ((route_tc \ ({src[p]} \X Node \X Node)) \cup
                               {<<pa, x, y>> \in ({src[p]} \X Node \X Node) :
                                   \/ <<pa, x, y>> \in route_tc
                                   \/ (<<pa, x, sw1>> \in route_tc /\ <<pa, sw0, y>> \in route_tc)})
                       ELSE route_tc
      BY <2>1 DEF Route
    <2>2. TypeOK'
      BY <2>1 DEF IndAuto, TypeOK, Route
    <2>3. Safety'
      <3>1. CASE ~((<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1))
        <4>1. route_tc' = route_tc
          BY <2>1b, <3>1, Z3
        <4>2. QED
          BY <4>1 DEF IndAuto, Safety
      <3>2. CASE (<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1)
        <4>0. \A y \in Node : <<src[p], sw1, y>> \in route_tc => y = sw1
          <5> SUFFICES ASSUME NEW y \in Node,
                             <<src[p], sw1, y>> \in route_tc
                       PROVE y = sw1
            OBVIOUS
          <5>1. <<src[p], sw1>> \notin route_dom
            BY <3>2, Z3
          <5>2. CASE y = sw1
            BY <5>2
          <5>3. CASE y # sw1
            <6>1. src[p] \in Node
              BY DEF IndAuto, TypeOK
            <6>2. <<src[p], sw1, y>> \in route_tc /\ sw1 # y
              BY <5>3, Z3
            <6>3. <<src[p], sw1>> \in route_dom
              BY <2>1, <6>1, <6>2 DEF IndAuto, StrConj_4
            <6>4. FALSE
              BY <5>1, <6>3, Z3
            <6>5. QED
              BY <6>4
          <5>4. QED
            BY <5>2, <5>3
        <4>0a. \A n, u, v \in Node :
                 (<<n, u, v>> \in route_tc' /\ <<n, u, v>> \notin route_tc) =>
                   (n = src[p] /\ <<src[p], u, sw1>> \in route_tc /\ <<src[p], sw0, v>> \in route_tc)
          BY <2>1b, <3>2, Z3
        <4>0b. \A u \in Node :
                 (<<src[p], u, sw1>> \in route_tc /\ u # sw1) => <<src[p], u>> \in route_dom
          <5> SUFFICES ASSUME NEW u \in Node,
                             <<src[p], u, sw1>> \in route_tc,
                             u # sw1
                       PROVE <<src[p], u>> \in route_dom
            OBVIOUS
          <5>1. src[p] \in Node
            BY DEF IndAuto, TypeOK
          <5>2. QED
            BY <2>1, <5>1 DEF IndAuto, StrConj_4
        <4>0c. \A u \in Node : <<src[p], u, sw1>> \in route_tc => u = sw1
          <5> SUFFICES ASSUME NEW u \in Node,
                             <<src[p], u, sw1>> \in route_tc
                       PROVE u = sw1
            OBVIOUS
          <5>1. CASE u = sw1
            BY <5>1
          <5>2. CASE u # sw1
            <6>1. src[p] \in Node
              BY DEF IndAuto, TypeOK
            <6>2. <<src[p], u>> \in route_dom
              BY <2>1, <5>2, <6>1 DEF IndAuto, StrConj_4
            <6>3. <<src[p], u, src[p]>> \in route_tc
              BY <6>1, <6>2 DEF IndAuto, StrConj_3
            <6>4. <<src[p], sw1, src[p]>> \in route_tc \/ <<src[p], src[p], sw1>> \in route_tc
              BY <2>1, <5>2, <6>1, <6>3 DEF IndAuto, Safety
            <6>5. CASE <<src[p], sw1, src[p]>> \in route_tc
              <7>1. <<src[p], sw1>> \in route_dom
                BY <2>1, <3>2, <6>1, <6>5 DEF IndAuto, StrConj_4
              <7>2. FALSE
                BY <3>2, <7>1, Z3
              <7>3. QED
                BY <7>2
            <6>6. CASE <<src[p], src[p], sw1>> \in route_tc
              <7>1. <<src[p], src[p]>> \in route_dom
                BY <2>1, <3>2, <6>1, <6>6 DEF IndAuto, StrConj_4
              <7>2. FALSE
                BY <6>1, <7>1 DEF IndAuto, StrConj_1
              <7>3. QED
                BY <7>2
            <6>7. QED
              BY <6>4, <6>5, <6>6
          <5>3. QED
            BY <5>1, <5>2
        <4>1. \A n, x \in Node : <<n, x, x>> \in route_tc'
          BY <2>1b, SMT DEF IndAuto, Safety, Route
        <4>2. \A n, x, y, z \in Node :
                (<<n, x, y>> \in route_tc' /\ <<n, y, z>> \in route_tc') => <<n, x, z>> \in route_tc'
          BY <2>1b, SMT DEF IndAuto, Safety, Route
        <4>3. \A n, x, y \in Node :
                (<<n, x, y>> \in route_tc' /\ <<n, y, x>> \in route_tc') => (x = y)
          <5> SUFFICES ASSUME NEW n \in Node,
                             NEW x \in Node,
                             NEW y \in Node,
                             <<n, x, y>> \in route_tc',
                             <<n, y, x>> \in route_tc'
                       PROVE x = y
            OBVIOUS
          <5>1. CASE x = y
            BY <5>1
          <5>2. CASE x # y
            <6>1. CASE <<n, x, y>> \in route_tc /\ <<n, y, x>> \in route_tc
              <7>1. FALSE
                BY <5>2, <6>1 DEF IndAuto, Safety
              <7>2. QED
                BY <7>1
            <6>2. CASE <<n, x, y>> \notin route_tc /\ <<n, y, x>> \in route_tc
              <7>1. n = src[p] /\ <<src[p], x, sw1>> \in route_tc /\ <<src[p], sw0, y>> \in route_tc
                BY <2>1b, <3>2, <6>2, Z3
              <7>2. x = sw1
                BY <4>0c, <7>1, Z3
              <7>3. <<src[p], y, sw1>> \in route_tc
                BY <6>2, <7>1, <7>2, Z3
              <7>4. y = sw1
                BY <4>0c, <7>3, Z3
              <7>5. FALSE
                BY <5>2, <7>2, <7>4
              <7>6. QED
                BY <7>5
            <6>3. CASE <<n, x, y>> \in route_tc /\ <<n, y, x>> \notin route_tc
              <7>1. n = src[p] /\ <<src[p], y, sw1>> \in route_tc /\ <<src[p], sw0, x>> \in route_tc
                BY <2>1b, <3>2, <6>3, Z3
              <7>2. y = sw1
                BY <4>0c, <7>1, Z3
              <7>3. <<src[p], x, sw1>> \in route_tc
                BY <6>3, <7>1, <7>2, Z3
              <7>4. x = sw1
                BY <4>0c, <7>3, Z3
              <7>5. FALSE
                BY <5>2, <7>2, <7>4
              <7>6. QED
                BY <7>5
            <6>4. CASE <<n, x, y>> \notin route_tc /\ <<n, y, x>> \notin route_tc
              <7>1. n = src[p] /\ <<src[p], x, sw1>> \in route_tc /\ <<src[p], sw0, y>> \in route_tc
                BY <2>1b, <3>2, <6>4, Z3
              <7>2. n = src[p] /\ <<src[p], y, sw1>> \in route_tc /\ <<src[p], sw0, x>> \in route_tc
                BY <2>1b, <3>2, <6>4, Z3
              <7>3. x = sw1
                BY <4>0c, <7>1, Z3
              <7>4. y = sw1
                BY <4>0c, <7>2, Z3
              <7>5. FALSE
                BY <5>2, <7>3, <7>4
              <7>6. QED
                BY <7>5
            <6>5. QED
              BY <6>1, <6>2, <6>3, <6>4
          <5>3. QED
            BY <5>1, <5>2
        <4>4. \A n, x, y, z \in Node :
                (<<n, x, y>> \in route_tc' /\ <<n, x, z>> \in route_tc') =>
                  (<<n, y, z>> \in route_tc' \/ <<n, z, y>> \in route_tc')
          BY <2>1b, <4>0, <4>0a, SMT DEF IndAuto, Safety, Route
        <4>5. QED
          BY <4>1, <4>2, <4>3, <4>4 DEF Safety
      <3>3. QED
        BY <3>1, <3>2
    <2>4. StrConj_0'
      BY <2>1 DEF IndAuto, StrConj_0, Route
    <2>5. StrConj_1'
      BY <2>1a, SMT DEF IndAuto, StrConj_1, Route
    <2>6. StrConj_2'
      BY <2>1 DEF IndAuto, StrConj_2, Route
    <2>7. StrConj_3'
      <3> SUFFICES ASSUME NEW n \in Node,
                         NEW x \in Node,
                         <<n, x>> \in route_dom'
                   PROVE <<n, x, n>> \in route_tc'
        BY DEF StrConj_3
      <3>1. CASE <<n, x>> \in route_dom
        <4>1. <<n, x, n>> \in route_tc
          BY <3>1 DEF IndAuto, StrConj_3
        <4>2. QED
          BY <2>1b, <4>1, Z3
      <3>2. CASE <<n, x>> \notin route_dom
        <4>1. n = src[p] /\ x = sw1
          BY <2>1a, <3>2, Z3
        <4>2. <<p, sw0, sw1>> \in pending
          BY <2>1 DEF Route
        <4>3. <<src[p], sw0, src[p]>> \in route_tc
          BY PendingSourceTc, <2>1, <4>2 DEF IndAuto
        <4>4. src[p] \in Node
          BY DEF IndAuto, TypeOK
        <4>5. <<src[p], sw1, sw1>> \in route_tc
          BY <4>4 DEF IndAuto, Safety
        <4>6. (<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1)
          BY <2>1a, <3>2, <4>1, Z3
        <4>7. <<src[p], sw1, src[p]>> \in
              {<<pa, u, v>> \in ({src[p]} \X Node \X Node) :
                  \/ <<pa, u, v>> \in route_tc
                  \/ (<<pa, u, sw1>> \in route_tc /\ <<pa, sw0, v>> \in route_tc)}
          BY <4>3, <4>4, <4>5, Z3
        <4>8. <<src[p], sw1, src[p]>> \in route_tc'
          BY <2>1b, <4>6, <4>7, Z3
        <4>9. QED
          BY <4>1, <4>8, Z3
      <3>3. QED
        BY <3>1, <3>2
    <2>8. StrConj_4'
      BY <2>1a, <2>1b, SMT DEF IndAuto, Safety, StrConj_4, StrConj_6, Route
    <2>9. \A q \in Packet, x, y \in Node :
            (<<q, x, y>> \in pending' /\ x # y) => <<x, y>> \in link
      <3> SUFFICES ASSUME NEW q \in Packet,
                         NEW x \in Node,
                         NEW y \in Node,
                         <<q, x, y>> \in pending',
                         x # y
                   PROVE <<x, y>> \in link
        OBVIOUS
      <3>1. CASE <<q, x, y>> \in pending
        BY <3>1 DEF IndAuto, StrConj_5
      <3>2. CASE <<q, x, y>> \notin pending
        <4>1. q = p /\ x = sw1 /\ y = sw2
          BY <2>1, <3>2 DEF Route, Z3
        <4>2. <<sw1, sw2>> \in link
          BY RouteAddsDirectLink, <2>1 DEF IndAuto
        <4>3. QED
          BY <4>1, <4>2, Z3
      <3>3. QED
        BY <3>1, <3>2
    <2>10. StrConj_5'
      <3> SUFFICES ASSUME NEW q \in Packet,
                         NEW x \in Node,
                         NEW y \in Node,
                         <<q, x, y>> \in pending',
                         x # y
                   PROVE <<x, y>> \in link'
        BY DEF StrConj_5
      <3>1. link' = link
        BY <2>1 DEF Route
      <3>2. <<x, y>> \in link
        BY <2>9
      <3>3. QED
        BY <3>1, <3>2, Z3
    <2>11. StrConj_6'
      <3> SUFFICES ASSUME NEW q \in Packet,
                         NEW x \in Node,
                         NEW y \in Node,
                         <<q, x, y>> \in pending',
                         x # src'[q]
                   PROVE <<src'[q], x>> \in route_dom'
        BY DEF StrConj_6
      <3>1. src' = src
        BY <2>1 DEF Route
      <3>2. CASE <<q, x, y>> \in pending
        <4>1. x # src[q]
          BY <3>1, <3>2, Z3
        <4>2. <<src[q], x>> \in route_dom
          BY <3>2, <4>1 DEF IndAuto, StrConj_6
        <4>3. <<src[q], x>> \in route_dom'
          BY <2>1a, <4>2, Z3
        <4>4. QED
          BY <3>1, <4>3, Z3
      <3>3. CASE <<q, x, y>> \notin pending
        <4>1. q = p /\ x = sw1 /\ y = sw2
          BY <2>1, <3>3 DEF Route, Z3
        <4>2. <<src[p], sw1>> \in route_dom'
          BY <2>1a, <3>1, <4>1, Z3
        <4>3. QED
          BY <3>1, <4>1, <4>2, Z3
      <3>4. QED
        BY <3>2, <3>3
    <2>12. StrConj_7'
      <3> SUFFICES ASSUME NEW n \in Node,
                         NEW x \in Node,
                         NEW y \in Node,
                         <<n, x, y>> \in route_tc',
                         x # y
                   PROVE <<x, y>> \in link' \/
                         (\E z \in Node : <<n, x, z>> \in route_tc' /\ z # x /\ z # y /\ <<n, z, y>> \in route_tc')
        BY DEF StrConj_7
      <3>1. link' = link
        BY <2>1 DEF Route
      <3>2. CASE ~((<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1))
        <4>1. route_tc' = route_tc
          BY <2>1b, <3>2, Z3
        <4>2. <<x, y>> \in link \/
              (\E z \in Node : <<n, x, z>> \in route_tc /\ z # x /\ z # y /\ <<n, z, y>> \in route_tc)
          BY <4>1 DEF IndAuto, StrConj_7
        <4>3. QED
          BY <3>1, <4>1, <4>2, Z3
      <3>3. CASE (<<src[p], sw1>> \notin route_dom) /\ (src[p] # sw1)
        <4>1. CASE <<n, x, y>> \in route_tc
          <5>1. <<x, y>> \in link \/
                (\E z \in Node : <<n, x, z>> \in route_tc /\ z # x /\ z # y /\ <<n, z, y>> \in route_tc)
            BY <4>1 DEF IndAuto, StrConj_7
          <5>2. QED
            BY <3>1, <2>1b, <3>3, <5>1, Z3
        <4>2. CASE <<n, x, y>> \notin route_tc
          <5>1. n = src[p] /\ <<src[p], x, sw1>> \in route_tc /\ <<src[p], sw0, y>> \in route_tc
            BY <2>1b, <3>3, <4>2, Z3
          <5>2. src[p] \in Node
            BY DEF IndAuto, TypeOK
          <5>3. <<src[p], sw0, sw0>> \in route_tc
            BY <5>2, <2>1 DEF IndAuto, Safety
          <5>4. <<src[p], sw1, sw1>> \in route_tc
            BY <5>2, <2>1 DEF IndAuto, Safety
          <5>5. CASE x = sw1
            <6>1. CASE y = sw0
              <7>1. <<p, sw0, sw1>> \in pending
                BY <2>1 DEF Route
              <7>2. sw0 # sw1
                BY <5>5, <6>1, Z3
              <7>3. <<sw0, sw1>> \in link
                BY <7>1, <7>2 DEF IndAuto, StrConj_5
              <7>4. <<sw1, sw0>> \in link
                BY <7>3 DEF IndAuto, StrConj_2
              <7>5. <<x, y>> \in link'
                BY <3>1, <5>5, <6>1, <7>4, Z3
              <7>6. QED
                BY <7>5, Z3
            <6>2. CASE y # sw0
              <7>1. sw0 # sw1
                <8>1. CASE sw0 = sw1
                  <9>1. y = sw1
                    BY NoOldNontrivialOutEdge, <3>3, <5>1, <8>1 DEF IndAuto
                  <9>2. FALSE
                    BY <6>2, <8>1, <9>1
                  <9>3. QED
                    BY <9>2
                <8>2. CASE sw0 # sw1
                  BY <8>2
                <8>3. QED
                  BY <8>1, <8>2
              <7>2. <<src[p], sw1, sw0>> \in route_tc'
                BY <2>1b, <3>3, <5>3, <5>4, Z3
              <7>3. <<src[p], sw0, y>> \in route_tc'
                BY <2>1b, <3>3, <5>1, Z3
              <7>4. QED
                BY <3>1, <5>1, <5>5, <6>2, <7>1, <7>2, <7>3, Z3
            <6>3. QED
              BY <6>1, <6>2
          <5>6. CASE x # sw1
            <6>1. CASE y = sw1
              <7>1. <<x, sw1>> \in link \/
                    (\E z \in Node : <<src[p], x, z>> \in route_tc /\ z # x /\ z # sw1 /\ <<src[p], z, sw1>> \in route_tc)
                BY <5>1, <5>6, <6>1 DEF IndAuto, StrConj_7
              <7>2. QED
                BY <3>1, <2>1b, <3>3, <5>1, <6>1, <7>1, Z3
            <6>2. CASE y # sw1
              <7>1. <<src[p], x, sw1>> \in route_tc'
                BY <2>1b, <3>3, <5>1, Z3
              <7>2. <<src[p], sw1, y>> \in route_tc'
                BY <2>1b, <3>3, <5>1, <5>4, Z3
              <7>3. QED
                BY <3>1, <5>1, <5>6, <6>2, <7>1, <7>2, Z3
            <6>3. QED
              BY <6>1, <6>2
          <5>7. QED
            BY <5>5, <5>6
        <4>3. QED
          BY <4>1, <4>2
      <3>4. QED
        BY <3>2, <3>3
    <2>13. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>10, <2>11, <2>12
        DEF IndAuto
  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF Next

====
