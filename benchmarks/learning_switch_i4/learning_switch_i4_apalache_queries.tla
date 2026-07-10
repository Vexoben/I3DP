---- MODULE learning_switch_i4_apalache_queries ----
EXTENDS learning_switch_i4

ClauseNoSelfLink ==
    \A x \in Node :
        <<x, x>> \notin link

ClauseSymmetricLink ==
    \A x, y \in Node :
        (<<x, y>> \in link) => (<<y, x>> \in link)

ClausePendingSameHopSource ==
    \A p \in Packet, x \in Node :
        (<<p, x, x>> \in pending) => (x = src[p])

ClauseDiagonalRouteTcNeedsRouteDom ==
    \A n, x \in Node :
        (<<n, n, x>> \in route_tc /\ n # x) => <<n, x>> \in route_dom

ClauseRouteDomNeedsReturnTc ==
    \A n, x \in Node :
        (<<n, x>> \in route_dom /\ n # x) => <<n, x, n>> \in route_tc

ClauseRouteTcSourceNeedsRouteDom ==
    \A n, x, y \in Node :
        (<<n, x, y>> \in route_tc /\ x # y /\ x # n) => <<n, x>> \in route_dom

ClauseRouteTcTargetNeedsRouteDom ==
    \A n, x, y \in Node :
        (<<n, x, y>> \in route_tc /\ x # y /\ y # n) => <<n, y>> \in route_dom

ClausePendingFromSourceNeedsLink ==
    \A p \in Packet, y \in Node :
        (<<p, src[p], y>> \in pending /\ src[p] # y) => <<src[p], y>> \in link

ClauseRouteDomNeedsIncidentLink ==
    \A n, x \in Node :
        <<n, x>> \in route_dom => (\E y \in Node : <<x, y>> \in link \/ <<y, x>> \in link)

ClausePendingNeedsSourceRouteDom ==
    \A p \in Packet, x, y \in Node :
        (<<p, x, y>> \in pending /\ x # src[p]) => <<src[p], x>> \in route_dom

ClausePendingNeedsLinkOrSource ==
    \A p \in Packet, x, y \in Node :
        (<<p, x, y>> \in pending /\ x # y) => (<<x, y>> \in link \/ x = src[p])

ClauseRouteTcComparableNeedsLink ==
    \A n, x, y \in Node :
        (<<n, x, y>> \in route_tc
            /\ x # y
            /\ \A z \in Node : (<<n, x, z>> \in route_tc /\ x # z) => (<<n, y, z>> \in route_tc \/ y = z))
            => (<<x, y>> \in link)

LearnedInv ==
    /\ Safety
    /\ ClauseNoSelfLink
    /\ ClauseSymmetricLink
    /\ ClausePendingSameHopSource
    /\ ClauseDiagonalRouteTcNeedsRouteDom
    /\ ClauseRouteDomNeedsReturnTc
    /\ ClauseRouteTcSourceNeedsRouteDom
    /\ ClauseRouteTcTargetNeedsRouteDom
    /\ ClausePendingFromSourceNeedsLink
    /\ ClauseRouteDomNeedsIncidentLink
    /\ ClausePendingNeedsSourceRouteDom
    /\ ClausePendingNeedsLinkOrSource
    /\ ClauseRouteTcComparableNeedsLink

ReturnedInv ==
    /\ TypeOKRandomBoundedSmall
    /\ LearnedInv

ExactInv ==
    /\ TypeOK
    /\ LearnedInv

InitCheck ==
    /\ Init

ReturnedInvStepCheck ==
    /\ ReturnedInv

ExactInvStepCheck ==
    /\ ExactInv

====
