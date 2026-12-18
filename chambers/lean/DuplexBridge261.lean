import DuplexRoof261
import DuplexPack261

/-! Each of the two sign sectors of the active-first simple
Hopf wall leads to a single component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch
open Binest.Simul (mix blending start finish higher above below)
variable {v k A m r u t : ℝ} {z w : Base}

theorem roof_cont (h : valid z) : ContinuousAt roof z := by
  have hh (u : ℝ) : ContinuousAt (fun z => width z u) z := by
    have hv : Continuous (fun z : Base => z.2.2) := by fun_prop
    unfold width
    rcases lt_or_gt_of_ne h.2.2 with h|h
    · apply (show ContinuousAt (fun z : Base => 1+z.1) z by fun_prop).congr_of_eventuallyEq
      filter_upwards [hv.continuousAt.eventually_lt_const h] with y hy
      simp [hy.not_gt]
    apply (show ContinuousAt (fun z : Base => u-z.1) z by fun_prop).congr_of_eventuallyEq
    filter_upwards [hv.continuousAt.eventually_const_lt h] with y hy
    simp [hy]
  have h₀ := hh 0
  have h₁ := hh 1
  unfold roof shade sign L
  fun_prop (disch := exact abs_ne_zero.mpr h.2.2)

theorem bridge (hz : valid z) (hw : valid w) (hh : 0<z.2.2 ↔ 0<w.2.2) :
    JoinedIn target (place 1 1 z (roof z)) (place 1 1 w (roof w)) := by
  let Z := fun t => (Binest.Simul.mix z.1 w.1 t,Binest.Simul.mix z.2.1 w.2.1 t,Binest.Simul.mix z.2.2 w.2.2 t)
  have he : Continuous Z := (blending _ _).prodMk ((blending _ _).prodMk (blending _ _))
  have hs (t : ℝ) (ht : t∈unitInterval) : valid (Z t) := by
    refine ⟨above hz.1 hw.1 ht,?_,?_⟩
    · have h := above hz.2.1 hw.2.1 ht
      simp only [Z,Binest.Simul.mix] at h ⊢
      linarith only [h]
    rcases lt_or_gt_of_ne hz.2.2 with h|h
    · exact (below h (lt_of_le_of_ne (le_of_not_gt (mt hh.mpr h.not_gt)) hw.2.2) ht).ne
    exact (above h (hh.mp h) ht).ne'
  have hj := step (V:=fun _ => 1) (K:=fun _ => 1) (U:=fun v => roof (Z v)) continuous_const
    continuous_const he (fun _ ht => (roof_cont (hs _ ht)).comp he.continuousAt)
    (fun _ ht => ⟨zero_lt_one,zero_lt_one,ceiling (hs _ ht)⟩)
  simpa only [Z,start,finish,Prod.mk.eta] using hj

theorem Range.display (h : Range A m r u) (hv : 0<v) (hk : 0<k) :
    ∃ z : Base, valid z ∧ z.2.2=r ∧ JoinedIn target (pair v k A m r u) (place 1 1 z (roof z)) := by
  let z := (if 0<r then u-A else A-1,m,r)
  have he : valid z := by
    exact ⟨by unfold z;dsimp;split <;> linarith only [h.scale,h.width],h.other,h.skew⟩
  have hx : Branch.width z u=A := by unfold Branch.width z;dsimp;split <;> ring
  have hh : range z u := by rw [range,hx];exact h
  have hj := summit hh he hv hk
  rw [show place v k z u=pair v k A m r u by rw [place,hx]] at hj
  exact ⟨z,he,rfl,hj⟩

theorem start_wall {a : Pair} (h : a.RailData) (hb : a.β<0) (hi : angularTag (a.form (-a.β))=1)
    (hf : Hopf.first (a.form (-a.β)) (1,0)<0) :
    ∃ z : Base, valid z ∧ (0<z.2.2 ↔ 0<a.μ) ∧ JoinedIn target (a.ride 1 (-a.β)) (place 1 1 z (roof z)) := by
  obtain ⟨v,k,A,m,r,u,hv,hk,hw,h'⟩ := pack h hb hi hf
  obtain ⟨z,hz,hr,hj⟩ := hw.display hv hk
  have he := zero_lt_one.trans hw.width
  refine ⟨z,hz,?_,?_⟩
  · rw [hr,h'];change 0<r ↔ 0<k*(r*u)/A
    rw [div_pos_iff_of_pos_right he,mul_pos_iff_of_pos_left hk,mul_pos_iff_of_pos_right (he.trans hw.scale)]
  rw [show -a.β=v*k*(2*m+r) by rw [h'];simp [P],h']
  exact hj

theorem active_first {a : Pair} {e : ℝ} (h : a.Rider e 1) (he : a.Solid e 1)
    (hb : a.β<0) (hi : angularTag (a.form e)=1) (hf : Hopf.first (a.form (-a.β)) (1,0)<0) :
    ∃ z : Base, valid z ∧ (0<z.2.2 ↔ 0<a.μ) ∧ JoinedIn target (a.ride 1 e) (place 1 1 z (roof z)) := by
  obtain ⟨z,hz,hs,hj⟩ := start_wall h.toRailData hb (by simpa [angularTag,Pair.form] using hi) hf
  have ht := h.source
  rw [a.rate] at ht
  exact ⟨z,hz,hs,(h.glides he (by linarith only [ht]) (by rw [a.rate];linarith only [ht,hb]) hj.source_mem).trans hj⟩
end Chambers.Twin.Branch