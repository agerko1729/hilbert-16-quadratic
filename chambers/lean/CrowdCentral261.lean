import CrowdGraph261
/-! Path connectedness of the first-sign zero wall in degree two. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Edge
variable {P Q : SecPair.Base} {x u r v s : ℝ}
def locus := {P : SecPair.Base | Edge P}

theorem path {X U R : ℝ→ℝ} (hx : Continuous X) (hu : Continuous U) (hr : Continuous R)
    (h : ∀s∈Icc (0:ℝ) 1,Base (X s) (U s) (R s)) :
    JoinedIn locus (plot (X 0) (U 0) (R 0)) (plot (X 1) (U 1) (R 1)) := by
  let F := fun s=>plot (X s) (U s) (R s)
  have hc : ContinuousOn F (Icc 0 1) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have hv := (h s hs).gap.ne'
    unfold F plot make U₀ coef den at *
    fun_prop (disch:=assumption)
  apply JoinedIn.ofLine hc rfl rfl
  rintro _ ⟨s,hs,rfl⟩
  exact (h s hs).value

theorem bridge (h : Edge P) : JoinedIn locus (plot 0 P.u P.r) P := by
  obtain ⟨k,hk⟩ := h.parts
  have hv := path (X:=fun y=>y*P.x) (U:=fun _=>P.u) (R:=fun _=>P.r)
    (by fun_prop) continuous_const continuous_const (fun _ hs=>pinch k hs)
  simpa only [zero_mul,one_mul,hk] using hv

private theorem lerp {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t∈Icc 0 1) : 0<(1-t)*a+t*b := by
  rcases ht.1.eq_or_lt with he|hp
  · simpa [←he] using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos hp hb)

theorem mid (h : Edge P) (k : Edge Q) : JoinedIn locus (plot 0 P.u P.r) (plot 0 Q.u Q.r) := by
  let U := fun t : ℝ=>(1-t)*P.u+t*Q.u
  let R := fun t : ℝ=>(1-t)*P.r+t*Q.r
  have hv : ∀t∈Icc (0:ℝ) 1,Base 0 (U t) (R t) := by
    intro t ht
    apply central (lerp h.1.up k.1.up ht) _ (lerp h.side.1 k.side.1 ht)
    have he := lerp (sub_pos.mpr h.parts.1.top) (sub_pos.mpr k.parts.1.top) ht
    linarith only [he]
  simpa [U,R] using path (X:=fun _=>0) continuous_const (by unfold U;fun_prop) (by unfold R;fun_prop) hv

theorem joins (h : Edge P) (k : Edge Q) : JoinedIn locus P Q :=
  h.bridge.symm.trans ((h.mid k).trans k.bridge)

theorem connected : IsPathConnected locus :=
  ⟨plot 0 (1/2) 1,(central (by norm_num) (by norm_num) (by norm_num)).value,
    fun _ h=>joins (central (by norm_num) (by norm_num) (by norm_num)).value h⟩
end Chambers.Fence.Crowd.Edge
