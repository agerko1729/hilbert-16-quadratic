import SctCutFar261

/-! A compact set of possible rim points defined
    by affine barriers, independent of the cycle.
    It varies upper semicontinuously with the field. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Dulac (V)
variable {P : Base} {r : ℝ} {p : Plane} {K : Set Plane}

def feasible (P : Base) (p : Plane) := cone P p ∧ ∀ w,Admissible P w → 0≤V w p

theorem cont_lo : Continuous lo := by unfold lo Base.a Base.d;fun_prop
theorem cont_hi : Continuous hi := by unfold hi Base.a Base.d;fun_prop

theorem closedCone : IsClosed {z : Base×Plane | cone z.1 z.2} := by
  have hh (k : Base→ℝ) (hk : Continuous k) :
      IsClosed {z : Base×Plane|z.2.1-k z.1*z.2.2≤1} :=
    isClosed_le (continuous_snd.fst.sub ((hk.comp continuous_fst).mul continuous_snd.snd)) continuous_const
  exact (hh lo cont_lo).inter (hh hi cont_hi)

theorem closedFeasible : IsClosed {z : Base×Plane | feasible z.1 z.2} := by
  apply closedCone.inter
  change IsClosed {z : Base×Plane|∀ w,Admissible z.1 w → 0≤V w z.2}
  simp_rw [imp_iff_not_or,ofPred_forall]
  apply isClosed_iInter; intro w
  have ha : Continuous (fun z : Base×Plane=>(z.1,w)) := by fun_prop
  exact (openAdmissible.preimage ha).isClosed_compl.union
    (isClosed_le continuous_const ((smoothV w).continuous.comp continuous_snd))

theorem allowed (hg : SecWeak.Gap P.a P.b (-P.h)) (hk : Wheel.Guard P.W K)
    (hp : p∈closure (Wheel.inner K)) : feasible P p :=
  ⟨coned hg hk hp,fun _ h=>(h.side hk _ hp).le⟩

theorem Far.pole (h : Far P r) (a : ℝ) : ∀ᶠ u in 𝓝[>] (0:ℝ),
    Admissible P (Cut.ramp P r (1-u) (drift P r-a*u)) := by
  obtain ⟨ha,hv,hd⟩:=h.scores
  let b:=fun t=>drift P r-a*t
  let x:=fun t:ℝ=> -b t
  let y:=fun t=> -((1-t)*(bend P r+b t)+b t*load P r)
  let z:=fun t=>t-1+a*b t
  have hx : 0<x 0 := by unfold x b;linarith only [hd]
  have hy : 0<y 0 := by
    unfold y b
    linarith only [hd,ha,mul_neg_of_neg_of_pos hd (show 0<load P r by linarith only [hv])]
  have hz : 0<4*x 0*y 0-0*z 0^2 := by linarith only [mul_pos hx hy]
  have hc : Continuous (fun t=>4*x t*y t-t*z t^2) := by unfold x y z b;fun_prop
  have hc' : Continuous x := by unfold x b;fun_prop
  filter_upwards [self_mem_nhdsWithin,(hc.continuousAt.eventually_const_lt hz).filter_mono nhdsWithin_le_nhds,
    (hc'.continuousAt.eventually_const_lt hx).filter_mono nhdsWithin_le_nhds] with t ht he hh p hp
  have hg : SecWeak.Gap (t*x t) (y t) (t*z t) := ⟨mul_pos ht hh,by linarith only [mul_pos (show 0<t from ht) he]⟩
  rw [h.residual]
  convert hg.pos (h.cross_ne hp) using 1
  unfold shape x y z b SecWeak.D;ring

theorem Far.sector (h : Far P r) (hp : feasible P p) :
    0<1-(cross P r p).1 ∧ 0<1-(cross P r p).1+drift P r*(cross P r p).2 := by
  let X:=(cross P r p).1
  let Y:=(cross P r p).2
  have hw : X+bend P r*Y≤1 := (h.chord p).trans_le (hp.1.weak h.between.1 h.between.2)
  have hd:=h.scores.2.2
  change 0<1-X ∧ 0<1-X+drift P r*Y
  rcases lt_trichotomy Y 0 with hy|hy|hy
  · have he : 0<1-X := by linarith only [hw,mul_pos_of_neg_of_neg h.scores.1 hy]
    exact ⟨he,add_pos he (mul_pos_of_neg_of_neg hd hy)⟩
  · have hn : p≠(1,0) := by
      rintro rfl
      have he : 0<scale P r := div_pos h.length (by positivity)
      unfold Y cross at hy;linarith only [he,hy]
    have he : X+bend P r*Y<1 := (h.chord p).trans_lt (hp.1.strict hn h.between.1 h.between.2)
    rw [hy] at he ⊢;constructor <;> linarith only [he]
  let a := (X+1)/Y
  have hh : a*Y=X+1 := div_mul_cancel₀ _ hy.ne'
  obtain ⟨u,hu,hv⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (h.pole a)).exists
  have he:=hp.2 _ hv
  rw [intercept] at he
  change 0≤1-(1-u)*X+(drift P r-a*u)*Y at he
  have hf : 0<1-X+drift P r*Y := by linarith only [he,congrArg (u*·) hh,show 0<u from hu]
  exact ⟨by linarith only [hf,mul_neg_of_neg_of_pos hd hy],hf⟩

end Chambers.Sct.Cut