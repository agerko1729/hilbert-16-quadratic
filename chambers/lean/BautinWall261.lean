import BautinSlope261

/-! Adapted from the accompanying manuscript's ChamberBautinWall
for the four-coordinate measured profile. -/
open Set FourCycles Filter BautinSlope
open BautinMixed (Arc)
open BautinArc (Third origin)
open scoped Topology
noncomputable section
namespace BautinWall
variable {a a' : BautinMixed.Profile} {q t b w x y z v : ℝ} {f g : ℝ→ℝ}

def Up (f : ℝ→ℝ) (s : Set ℝ) :=
  ∀ x∈s, DifferentiableAt ℝ f x ∧ (f x=0 → 0 < deriv f x)

theorem launch (hx : 0 < x) (h : Up f (Ioc 0 x))
    (ha : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < f z) : 0 < f x := by
  have hh : ∀ᶠ z in 𝓝[>] (0:ℝ), z∈Ioo 0 x := Ioo_mem_nhdsGT hx
  obtain ⟨t,ht,h₀⟩ := (hh.and ha).exists
  exact Excursion.upcross ht.2 (fun _ hu => (h _ ⟨ht.1.trans_le hu.1,hu.2⟩).1)
       (fun _ hu => (h _ ⟨ht.1.trans_le hu.1,hu.2⟩).2) h₀.le

theorem finish (h : Up f (Ici x)) (hf : Tendsto f atTop (𝓝 0))
    (hz : ∀ᶠ z in atTop, 0 ≤ f z → 0 < deriv f z) : f x < 0 := by
  by_contra! bad
  have hp (y : ℝ) (hy : x < y) : 0 < f y :=
    Excursion.upcross hy (fun _ hr => (h _ hr.1).1) (fun _ hr => (h _ hr.1).2) bad
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hz.and (eventually_gt_atTop x))
  have hc := hp t (ht _ le_rfl).2
  obtain ⟨u,hu,he⟩ := ((eventually_gt_atTop t).and (hf.eventually_lt_const hc)).exists
  exact he.not_gt (Excursion.rises hu
     (fun _ hv => (h _ (ht _ hv.1).2.le).1.continuousAt.continuousWithinAt)
     (fun _ hv => (ht _ hv.1.le).1 (hp _ (ht _ hv.1.le).2).le))

theorem no_order (hp : Third a) (hr : Third a') (fh : Arc a b f) (gh : Arc a' b g) (ho : a.q < a'.q) :
    False := by
  have hb : good b := ⟨fh.bot,fh.top⟩
  have hq := valid hp
  have ht := valid hr
  have h₀ : origin a' b < origin a b := by
    rw [matchC hr,matchC hp]
    exact decrease hq ht ho (fun _ hv => start_falls hv hb)
  have hf (x : ℝ) (hx : 0 < x) := profile hp fh hx
  have hg (x : ℝ) (hx : 0 < x) := profile hr gh hx
  have hd (x : ℝ) (hx : 0 < x) := ((hf _ hx).2.2.2.sub (hg _ hx).2.2.2)
  have key (x : ℝ) (hx : 0 < x) (hv : 0 < P a.q b x⁻¹ (g x)) :
      R a'.q b x⁻¹ (g x) < R a.q b x⁻¹ (g x) :=
    compare hq ht ho hb (inv_pos.mpr hx) (hg x hx).1 (hg x hx).2.1 hv
  have he : Up (f-g) (Ioi 0) := by
    intro x hx
    refine ⟨(hd x hx).differentiableAt,fun h => ?_⟩
    have e : f x=g x := sub_eq_zero.mp h
    rw [(hd x hx).deriv,e,sub_pos]
    exact div_lt_div_of_pos_right (key x hx (e ▸ (hf x hx).2.2.1)) hx
  have hz : 0 < (f-g) 1 := launch zero_lt_one (fun _ hh => he _ hh.1)
     ((fh.left.sub gh.left).eventually_const_lt (sub_pos.mpr h₀))
  apply hz.not_gt
  apply finish (x:=1) (fun x hx => he x (show 0<x from zero_lt_one.trans_le hx))
        (show Tendsto (f-g) atTop (𝓝 0) by simpa only [sub_self] using! fh.right.sub gh.right)
  filter_upwards [eventually_gt_atTop (0:ℝ), eventual hq hb fh.right gh.right] with x hx hu heq
  rw [(hd x hx).deriv,sub_pos]
  apply div_lt_div_of_pos_right _ hx
  refine (key x hx hu.1).trans_le (sub_nonneg.mp ?_)
  rw [equality (hf x hx).2.2.1 hu.1]
  exact mul_nonneg hu.2.le heq

/-- No smooth variation of separatrices is required in this test. -/
theorem unique (hp : Third a) (hr : Third a') (fh : Arc a b f) (gh : Arc a' b g) :
    a.q=a'.q :=
  le_antisymm (le_of_not_gt (fun h => no_order hr hp gh fh h))
              (le_of_not_gt (fun h => no_order hp hr fh gh h))

end BautinWall
