import RootBranch261
import WeakRows261

/-! For two equilibria distinct from a marked focus, detect a
node at infinity whose direction separates the two secants.
No labeling of the projective directions is required. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sector
open Chambers.Affine
variable {f : Coeff} {v m x : Plane}

def pole (f : Coeff) (v : Plane) := turn f v * radial f (v,0)

theorem pole_ne (hi : ¬badInfinity f) (hv : v ≠ 0) (ha : ang f v = 0) : pole f v ≠ 0 := by
  refine mul_ne_zero (fun he => hi ⟨v,hv,ha,.inr he⟩) ?_
  intro he
  have hn : 0 < v.1^2+v.2^2 := by
    rcases eq_or_ne v.1 0 with h|h
    · have hg : v.2 ≠ 0 := fun he => hv (Prod.ext h he)
      positivity
    · positivity
  change v.1*(hom f v 0).1 + v.2*(hom f v 0).2 = 0 at he
  have hh : hom f v 0 = 0 := by
    unfold ang at ha
    have hx : (v.1^2+v.2^2)*(hom f v 0).1 = 0 := by linear_combination v.1*he-v.2*ha
    have hy : (v.1^2+v.2^2)*(hom f v 0).2 = 0 := by linear_combination v.2*he+v.1*ha
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hn.ne') ((mul_eq_zero.mp hy).resolve_left hn.ne')
  exact hi ⟨v,hv,ha,.inl hh⟩

theorem scale_a (t : ℝ) (f : Coeff) (v : Plane) : ang f (t • v) = t^3 * ang f v := by
  simp [ang,hom]; ring

theorem scale_p (t : ℝ) (f : Coeff) (v : Plane) : pole f (t • v) = t^6 * pole f v := by
  have ha : turn f (t • v) = t^3*turn f v := by simp [turn]; ring
  have hb : radial f (t • v,0) = t^3*radial f (v,0) := by simp [radial,hom]; ring
  rw [pole,pole,ha,hb]; ring

theorem parallel (hv : v ≠ 0) (hh : wedge v x = 0) : ∃ t : ℝ, x = t • v := by
  unfold wedge at hh
  rcases eq_or_ne v.1 0 with he|he
  · have hn : v.2 ≠ 0 := fun hz => hv (Prod.ext he hz)
    refine ⟨x.2/v.2,?_⟩
    ext <;> simp <;> field_simp; linarith
  refine ⟨x.1/v.1,?_⟩
  ext <;> simp <;> field_simp; linarith

theorem secant (h : vel f m = 0) (hx : vel f x = 0) :
    act (jac f m) (x-m) = -hom f (x-m) 0 := by
  have he : vel f x = vel f m + act (jac f m) (x-m) + hom f (x-m) 0 := by
    ext <;> simp [vel,hom,act,jac] <;> ring
  rw [h,hx,zero_add] at he
  exact eq_neg_of_add_eq_zero_left he.symm

theorem off (h : vel f m = 0) (hc : CW f m) (hx : vel f x = 0) (hn : x ≠ m)
    (hv : v ≠ 0) (ha : ang f v = 0) : wedge v (x-m) ≠ 0 := by
  intro he
  have hh := hc _ (sub_ne_zero.mpr hn)
  rw [secant h hx] at hh
  have he' : ang f (x-m) ≠ 0 := by
    intro hj
    unfold ang at hj
    simp only [wedge,Prod.fst_neg,Prod.snd_neg] at hh
    linarith
  obtain ⟨t,ht⟩ := parallel hv he
  exact he' (by rw [ht,scale_a,ha,mul_zero])

abbrev Pairing := Coeff × Plane × Plane × Plane

def area (w : Pairing) (v : Plane) :=
  wedge v (w.2.2.1-w.2.1) * wedge v (w.2.2.2-w.2.1)
def sees (w : Pairing) (v : Plane) :=
  ang w.1 v = 0 ∧ pole w.1 v < 0 ∧ area w v < 0
def split (w : Pairing) := ∃ v, sees w v

theorem normalized {w : Pairing} (h : split w) : ∃ v ∈ Metric.sphere (0:Plane) 1, sees w v := by
  obtain ⟨v,ha,hb,hc⟩ := h
  have hn : v ≠ 0 := by intro he; simp [he,area,wedge] at hc
  let c := ‖v‖⁻¹
  have hp : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hn)
  refine ⟨c • v,?_,by rw [scale_a,ha,mul_zero],?_,?_⟩
  · simp [norm_smul,c,hn]
  · rw [scale_p]; exact mul_neg_of_pos_of_neg (pow_pos hp _) hb
  · have he : area w (c • v) = c^2*area w v := by simp [area,wedge]; ring
    rw [he]; exact mul_neg_of_pos_of_neg (pow_pos hp _) hc

theorem ang_cont : Continuous (fun q : Pairing × Plane => ang q.1.1 q.2) := by
  unfold ang hom; fun_prop
theorem pole_cont : Continuous (fun q : Pairing × Plane => pole q.1.1 q.2) := by
  unfold pole turn radial hom; fun_prop
theorem area_cont : Continuous (fun q : Pairing × Plane => area q.1 q.2) := by
  unfold area wedge; fun_prop

theorem open_split {w : Pairing} (h : split w) : ∀ᶠ q in 𝓝 w, split q := by
  obtain ⟨v,ha,hb,hc⟩ := h
  have hn : v ≠ 0 := by intro he; simp [he,area,wedge] at hc
  obtain ⟨r,hr,ht,hp⟩ := root_branch' (left_ne_zero_of_mul hb.ne) hn ha
  have hj : Tendsto (fun q : Pairing => (q,r q.1)) (𝓝 w) (𝓝 (w,v)) :=
    tendsto_id.prodMk_nhds (hr ▸ ht.tendsto.comp (continuous_fst.tendsto w))
  filter_upwards [(continuous_fst.tendsto w).eventually hp,
    hj.eventually (pole_cont.continuousAt.eventually_lt_const hb),
    hj.eventually (area_cont.continuousAt.eventually_lt_const hc)] with q hq hm hs
  exact ⟨r q.1,hq.2,hm,hs⟩

theorem closed_split {a b : Plane} (hi : ¬badInfinity f) (h : vel f m = 0)
    (hc : CW f m) (ha : vel f a = 0) (hb : vel f b = 0) (h₁ : a ≠ m) (h₂ : b ≠ m)
    (hn : ¬split (f,m,a,b)) : ∀ᶠ w in 𝓝 ((f,m,a,b):Pairing), ¬split w := by
  let w : Pairing := (f,m,a,b)
  let B : Set (Pairing × Plane) := {q | ¬sees q.1 q.2}
  have he : {w} ×ˢ Metric.sphere (0:Plane) 1 ⊆ interior B := by
    rintro ⟨w',v⟩ ⟨rfl,hv⟩
    have hu : v ≠ 0 := by intro hq; simp [hq] at hv
    rw [mem_interior_iff_mem_nhds]
    rcases eq_or_ne (ang f v) 0 with hz|hz
    · rcases lt_or_gt_of_ne (pole_ne hi hu hz) with ht|ht
      · have hn' : 0 < area w v :=
          lt_of_le_of_ne (le_of_not_gt (fun he => hn ⟨v,hz,ht,he⟩))
            (mul_ne_zero (off h hc ha h₁ hu hz) (off h hc hb h₂ hu hz)).symm
        filter_upwards [area_cont.continuousAt (x:=(w,v)) |>.eventually_const_lt hn'] with y hy
        exact fun hh => hy.not_gt hh.2.2
      filter_upwards [pole_cont.continuousAt (x:=(w,v)) |>.eventually_const_lt ht] with y hy
      exact fun hh => hy.not_gt hh.2.1
    filter_upwards [ang_cont.continuousAt (x:=(w,v)) |>.eventually_ne hz] with y hy
    exact fun hh => hy hh.1
  obtain ⟨A,D,hA,_,hB,hD,hh⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior he
  filter_upwards [hA.mem_nhds (hB (mem_singleton _))] with y hy hg
  obtain ⟨u,hu,hk⟩ := normalized hg
  exact interior_subset (hh (show (y,u) ∈ A ×ˢ D from ⟨hy,hD hu⟩)) hk

end Chambers.Sector
