import SkiesPole261

/-! Uniform comparison over unit directions. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.TiltStep
variable {ι : Type*} [TopologicalSpace ι] {i : ι}
variable {r : ι→Par} {n b c x y s u z e : ι→ℝ}
set_option maxHeartbeats 800000 in
theorem contOrd (hr : ContinuousAt r i) (hn : ContinuousAt n i) (hb : ContinuousAt b i)
    (hc : ContinuousAt c i) (hx : ContinuousAt x i) (hy : ContinuousAt y i) (hs : ContinuousAt s i)
    (hu : ContinuousAt u i) (hz : ContinuousAt z i) (hE : E (r i)≠0) :
    ContinuousAt (fun i=>ordinary (r i) (n i) (b i) (c i) (x i) (y i) (s i) (u i) (z i)) i := by
  have ha : ContinuousAt (fun i=>a (r i)) i := by unfold a E pn Fn L k l p m F;fun_prop (disch := assumption)
  have hj : ContinuousAt (fun i=>j (r i)) i := by unfold j E pn Fn L k l p m C F;fun_prop (disch := assumption)
  unfold ordinary score inc dt changeL t P line pn Fn L k l p m F
  dsimp only
  fun_prop (disch := assumption)

set_option maxHeartbeats 800000 in
theorem contPole (hr : ContinuousAt r i) (hb : ContinuousAt b i)
    (hc : ContinuousAt c i) (hx : ContinuousAt x i) (hy : ContinuousAt y i)
    (hs : ContinuousAt s i) (he : ContinuousAt e i) (hE : E (r i)≠0) :
    ContinuousAt (fun i=>resolved (r i) (b i) (c i) (x i) (y i) (s i) (e i)) i := by
  have ha : ContinuousAt (fun i=>a (r i)) i := by unfold a E pn Fn L k l p m F;fun_prop (disch := assumption)
  have hj : ContinuousAt (fun i=>j (r i)) i := by unfold j E pn Fn L k l p m C F;fun_prop (disch := assumption)
  unfold resolved polar score inc dt t P line pn Fn L k l p m F
  dsimp only
  fun_prop (disch := assumption)

theorem unit_dir {v : Plane} (hv : v∈Metric.sphere 0 1) : v.1≠0 ∨ v.2≠0 := by
  by_contra! hh
  have he : v=0 := Prod.ext hh.1 hh.2
  simp [he] at hv
theorem exhaust {r : Par} {n b c x y s : ℝ}
    (h : ∀v∈Metric.sphere (0:Plane) 1,(x-s)*v.2=(y+s)*v.1 → 0<ordinary r n b c x y s v.1 v.2)
    (he : x≠s ∨ y≠ -s) : 0<actual r n b c x y s := by
  let w : Plane := (x-s,y+s)
  have hp : w≠0 := by
    intro h
    have hh : x-s=0 := congrArg Prod.fst h
    have hg : y+s=0 := congrArg Prod.snd h
    rcases he with h|h <;> apply h <;> linarith
  let e := ‖w‖⁻¹
  have hi : e • w∈Metric.sphere 0 1 := by
    simp [e,norm_smul,norm_ne_zero_iff.mpr hp]
  have hk := h _ hi (by change (x-s)*(e*(y+s))=(y+s)*(e*(x-s));ring)
  change 0<ordinary r n b c x y s (e*(x-s)) (e*(y+s)) at hk
  rw [extend] at hk;exact pos_of_mul_pos_right hk (sq_nonneg e)

theorem surround (hr : ContinuousAt r i) (hn : ContinuousAt n i) (hb : ContinuousAt b i)
    (hc : ContinuousAt c i) (hx : ContinuousAt x i) (hy : ContinuousAt y i) (hs : ContinuousAt s i)
    (hE : E (r i)≠0) (hB : b i=0) (hC : c i=0)
    (h : ∀u z,u≠0 ∨ z≠0 → (x i-s i)*z=(y i+s i)*u → 0<base (r i) (x i) (s i) u z) :
    ∀ᶠ j in 𝓝 i, x j≠s j ∨ y j≠ -s j → 0<actual (r j) (n j) (b j) (c j) (x j) (y j) (s j) := by
  have ha : ∀ᶠ j in 𝓝 i, ∀v∈Metric.sphere (0:Plane) 1,
      (x j-s j)*v.2=(y j+s j)*v.1 → 0<ordinary (r j) (n j) (b j) (c j) (x j) (y j) (s j) v.1 v.2 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hp : ContinuousAt (fun j:ι×Plane=>j.1) (i,v) := continuousAt_fst
    have hu : ContinuousAt (fun j:ι×Plane=>j.2.1) (i,v) := by fun_prop
    have hz : ContinuousAt (fun j:ι×Plane=>j.2.2) (i,v) := by fun_prop
    by_cases he : (x i-s i)*v.2=(y i+s i)*v.1
    · have hv' : 0<ordinary (r i) (n i) (b i) (c i) (x i) (y i) (s i) v.1 v.2 := by
        rw [hB,hC,limit];exact h _ _ (unit_dir hv) he
      have hh := contOrd (hr.comp_of_eq hp rfl) (hn.comp_of_eq hp rfl) (hb.comp_of_eq hp rfl)
        (hc.comp_of_eq hp rfl) (hx.comp_of_eq hp rfl) (hy.comp_of_eq hp rfl) (hs.comp_of_eq hp rfl) hu hz hE
      exact (continuousAt_const.eventually_lt hh hv').mono fun _ hh _=>hh
    have hm : ContinuousAt (fun j:ι×Plane=>(x j.1-s j.1)*j.2.2-(y j.1+s j.1)*j.2.1) (i,v) :=
      ((((hx.sub hs).comp_of_eq hp rfl).mul hz).sub (((hy.add hs).comp_of_eq hp rfl).mul hu))
    exact (hm.eventually_ne (sub_ne_zero.mpr he)).mono fun _ hh he=>(hh (sub_eq_zero.mpr he)).elim
  exact ha.mono fun j hh=>exhaust hh
end Chambers.Skies.TiltStep