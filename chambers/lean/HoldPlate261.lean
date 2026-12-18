import HoldAir261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel Cut
variable {P:Base} {K B:Set Plane} {p:Plane}
def plate (B:Set Plane) : Set (Base×Plane):=
  {z | z.2=0 ∨ ∃y∈B, y∈sky z.1 ∧ ∃r∈Icc (0:ℝ) 1, z.2=r • y}
theorem plate_closed (hB:IsCompact B) : IsClosed (plate B) :=by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hn:z.2≠0:=fun e=>hz (.inl e)
  let pair:=fun w:(Base×Plane)×Plane×ℝ=>(w.1.1,w.2.1)
  let test:=fun w:(Base×Plane)×Plane×ℝ=>w.2.2 • w.2.1
  have hc:Continuous pair:=by unfold pair;fun_prop
  have hd:Continuous test:=by unfold test;fun_prop
  have hv:IsClosed {w:(Base×Plane)×Plane×ℝ|pair w∈closure loops ∧ w.1.2=test w}:=
    (isClosed_closure.preimage hc).inter (isClosed_eq continuous_fst.snd hd)
  have hh:∀ᶠ u in 𝓝 z,∀r∈B ×ˢ Icc (0:ℝ) 1, ¬(pair (u,r)∈closure loops ∧ u.2=test (u,r)) :=by
    apply (hB.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro r hr
    apply hv.isOpen_compl.eventually_mem
    intro hw;exact hz (.inr ⟨r.1,hr.1,hw.1,r.2,hr.2,hw.2⟩)
  filter_upwards [hh,continuous_snd.continuousAt.eventually_ne hn] with u hu hn hp
  rcases hp with he|⟨y,hy,hg,r,hr,hp⟩
  · exact hn he
  exact hu (y,r) ⟨hy,hr⟩ ⟨hg,hp⟩
theorem plate_contains (hc:Sectorial P) (h:Guard P.W K) (hb:closure (Wheel.inner K)⊆B)
    (hp:p∈closure (Wheel.inner K)) : (P,p)∈plate B:=by
  rcases eq_or_ne p 0 with he|he
  · exact .inl he
  obtain ⟨q,hq,r,hr,he⟩:=h.chord hp he
  exact .inr ⟨q,hb (Guard.rim_closure hq),subset_closure ⟨hc,K,h,hq⟩,r,⟨hr.1.le,hr.2⟩,he⟩
theorem plate_spin (h:Air P) (hp:(P,p)∈plate B) (hn:p≠0) (hs:p≠(1,0)):0<spin P.W p:=by
  rcases hp with he|⟨q,_,hq,r,⟨hl,hu⟩,he⟩
  · exact (hn he).elim
  change p=r • q at he
  rcases hu.eq_or_lt with rfl|hu
  · rw [one_smul] at he
    rw [←he] at hq;exact sky_spin hq h.apart hn hs
  have hv:0<r:=lt_of_le_of_ne hl (fun e=>hn (by rw [he,←e,zero_smul]))
  have ht:0≤spin P.W q:=by simpa using sky_track hq 0
  rw [he]
  exact (show Rotor P.W from SecWeak.rotor ..).inner (h.ne hq) ht ⟨hv,hu⟩
end Chambers.Sct.Hold