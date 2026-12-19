import CrestTrack261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
variable {u:ℝ}

theorem cover (hp:p.saddleRange) (hy:0<s.2) (hg:m.2<s.2):
    ∃ K:Set Plane, ∃ M,IsCompact K ∧ ∀ᶠ w:Pair in 𝓝 ((code p,m),s),
    spread M w.2 w.1.2 ∧ ∀ x,(w,x)∈occurs J → x∈K ∧ spread M w.2 (x+w.1.2):=by
  obtain ⟨S,M,hs,_,hh⟩:=container (J:=J) hp hy hg
  let B:=Metric.closedBall m 1
  let K:=(fun z:Plane×Plane=>z.1-z.2) '' (S×ˢB)
  have hc:IsCompact K:=(hs.prod (isCompact_closedBall _ _)).image (by fun_prop)
  refine ⟨K,M,hc,?_⟩
  have ht:∀ᶠ w:Pair in 𝓝 ((code p,m),s),w.1.2∈B:=continuousAt_fst.snd.eventually
    (Metric.closedBall_mem_nhds m zero_lt_one)
  filter_upwards [hh,ht] with w hw ht
  refine ⟨hw.1,?_⟩
  intro x h
  obtain ⟨ha,hb⟩:=hw.2 _ h
  exact ⟨⟨(x+w.1.2,w.1.2),⟨ha,ht⟩,add_sub_cancel_right ..⟩,hb⟩
theorem clearTrack (hp:p.saddleRange) (hy:0<s.2) (hg:m.2<s.2):
    IsCompact (track p m s J) ∧ ∀ x∈track p m s J,0<(x+m).2 ∧
      ((x+m).2<s.2 ∨ x+m=s):=by
  obtain ⟨S,M,hs,hl,hh⟩:=container (J:=J) hp hy hg
  let T:Set (Pair×Plane):={w|w.2+w.1.1.2∈S ∧
    (w.2+w.1.1.2).2≤w.1.2.2 ∧ |(w.2+w.1.1.2).1-w.1.2.1|≤M*(w.1.2.2-(w.2+w.1.1.2).2)}
  have hT:IsClosed T:=by
    have hc:Continuous (fun w:Pair×Plane=>w.2+w.1.1.2):=by fun_prop
    have hv:Continuous (fun w:Pair×Plane=>w.1.2):=by fun_prop
    exact (hs.isClosed.preimage hc).inter ((isClosed_le hc.snd hv.snd).inter
      (isClosed_le (hc.fst.sub hv.fst).abs ((continuous_const (y:=M)).mul (hv.snd.sub hc.snd))))
  have ht (x) (hx:x∈track p m s J):x+m∈S ∧ (x+m).2≤s.2 ∧ |(x+m).1-s.1|≤M*(s.2-(x+m).2):=by
    change (((code p,m),s),x)∈T
    by_contra hn
    apply in_track hx
    filter_upwards [hT.isOpen_compl.mem_nhds hn,continuousAt_fst.eventually hh] with w hw he hv
    obtain ⟨hK,hA,hB⟩:=he.2 w.2 hv
    exact hw ⟨hK,hA.le,hB⟩
  constructor
  · have hw:IsCompact ((fun z:Plane=>z-m) '' S):=hs.image (by fun_prop)
    exact hw.of_isClosed_subset (closed_track ..) (fun x h=>⟨x+m,(ht x h).1,add_sub_cancel_right ..⟩)
  intro x hx
  obtain ⟨h,h₁,h₂⟩:=ht _ hx
  refine ⟨hl _ h,?_⟩
  rcases h₁.eq_or_lt with hu|hu
  · rw [hu,sub_self,mul_zero] at h₂
    exact .inr (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h₂)) hu)
  exact .inl hu
end Chambers.Crest