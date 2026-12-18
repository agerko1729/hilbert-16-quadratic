/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Matched launch and opposite slopes bound both turn heights. -/
import AscendFlightTail261
open Set Filter FourCycles FourCycles.Excursion
open ChamberFlightTail
open scoped Topology
noncomputable section
namespace ChamberFlightBound
variable {c d E L M x y a b w : ℝ} {F G : ℝ → ℝ}

def energy (f : Flight F) (x : ℝ) := f.p.speed x^2/2
def cover (E x : ℝ) := 4*E*Real.sqrt x
def shift (d x : ℝ) := d*x^2/2
def base (M E : ℝ) (f : Flight F) := ∀ x ∈ Ioo 0 (min M f.h), |F x| ≤ E/Real.sqrt x

theorem energyC (f : Flight F) : ContinuousOn (energy f) (Icc 0 f.h) := (f.p.cont.pow 2).div_const 2
theorem energyD (f : Flight F) (hx : x ∈ Ioo 0 f.h) :
    HasDerivAt (energy f) (-f.p.speed x-F x) x := by
  simpa only [neg_one_mul] using! f.p.energy _ hx
theorem energyZ (f : Flight F) : energy f f.h=0 := by simp [energy,f.p_rest]
theorem coverC (E : ℝ) : Continuous (cover E) := by unfold cover;fun_prop
theorem coverD (hx : 0<x) : HasDerivAt (cover E) (2*(E/Real.sqrt x)) x := by
  refine ((Real.hasDerivAt_sqrt hx.ne').const_mul (4*E)).congr_deriv ?_
  ring
theorem shiftC (d : ℝ) : Continuous (shift d) := by unfold shift;fun_prop
theorem shiftD (d x : ℝ) : HasDerivAt (shift d) (d*x) x := by
  refine ((((hasDerivAt_id' x).fun_pow 2).const_mul d).div_const 2).congr_deriv ?_
  norm_num;ring

theorem slow (f : Flight F) (g : Flight G) (hg : x ∈ Ioo 0 g.h) (hf : x ∈ Ioo 0 f.h)
    (h : energy f x < energy g x) : f.p.speed x < g.p.speed x := by
  apply (sq_lt_sq₀ (f.p.pos x hf).le (g.p.pos x hg).le).mp
  unfold energy at h;linarith only [h]

theorem cost_initial (f : Flight F) (g : Flight G) (hE : 0 < E) (hM : 0 < M)
    (hv : base M E f) (hw : base M E g) (h : f.p.speed 0=g.p.speed 0)
    (hl : f.h < g.h) :
    energy g (min M f.h) ≤ energy f (min M f.h)+cover E (min M f.h) := by
  let r := min M f.h
  have hr := lt_min hM f.h_pos
  have he : r ≤ f.h := min_le_right _ _
  let V := fun x => energy f x+cover E x-energy g x
  have hc : ContinuousOn V (Icc 0 r) :=
    (((energyC f).mono (Icc_subset_Icc_right he)).add (coverC E).continuousOn).sub
      ((energyC g).mono (Icc_subset_Icc_right (he.trans hl.le)))
  have hh : 0 ≤ V 0 := by unfold V energy cover;rw [h,Real.sqrt_zero];linarith
  rw [←sub_nonneg]
  change 0 ≤ V r
  refine nonneg_end (f:=V) hr hc (positive_after hc hh ?_)
  intro t ht hz
  have ht₀ := ht.1
  have h₀ : t ∈ Ioo 0 f.h := ⟨ht.1,ht.2.trans_le he⟩
  have h₁ : t ∈ Ioo 0 g.h := ⟨ht.1,h₀.2.trans hl⟩
  have ht' := ht.2.trans_le (min_le_left _ _)
  have hd := ((energyD f h₀).fun_add (coverD (E:=E) ht.1)).fun_sub (energyD g h₁)
  have ha : 0 < cover E t := by unfold cover;positivity
  have hu := slow f g h₁ h₀ (show energy f t<energy g t by unfold V at hz;linarith only [hz,ha])
  unfold V;rw [hd.deriv]
  linarith only [hu,(abs_le.mp (hv _ ht)).2,(abs_le.mp (hw _ ⟨ht₀,lt_min ht' h₁.2⟩)).1]

theorem cost_low (g : Flight G) (he : 0 < E) (hv : base M E g)
    (ha : 0 < a) (hb : a ≤ M) (hc : M ≤ g.h) :
    cover E a-energy g a ≤ cover E M-energy g M := by
  apply inc hb ((coverC E).continuousOn.sub ((energyC g).mono (Icc_subset_Icc ha.le hc)))
  intro t ht
  have hu := ha.trans ht.1
  have hv' : t ∈ Ioo 0 g.h := ⟨hu,ht.2.trans_le hc⟩
  exact ⟨_,(coverD hu).fun_sub (energyD g hv'),by
    linarith only [g.p.pos t hv',(abs_le.mp (hv t ⟨hu,lt_min ht.2 hv'.2⟩)).1,
      show 0 < E/Real.sqrt t by positivity]⟩

def delta (c d : ℝ) := par d-par c

theorem delta_pos (hd : Low d) (hc : c<d) : 0 < delta c d := by
  unfold delta par
  linarith only [mul_pos (sub_pos.mpr hc) (show 0 < 1-c-d by linarith only [hd.2,hc])]

theorem cost_high (g : Flight G) (hM : 0 < M) (hc : Low c)
    (hg : Above g M d) (ha : M ≤ a) (hb : a ≤ g.h) :
    shift (delta c d) g.h ≤ energy g a+shift (delta c d) a := by
  let D := delta c d
  have he := (energyC g).mono (Icc_subset_Icc_left (hM.le.trans ha))
  have hu : -energy g a-shift D a ≤ -energy g g.h-shift D g.h := by
    apply inc hb (he.neg.sub (shiftC D).continuousOn)
    intro t ht
    have ht' : t ∈ Ioo 0 g.h := ⟨hM.trans (ha.trans_lt ht.1),ht.2⟩
    refine ⟨_,(energyD g ht').neg.fun_sub (shiftD D t),?_⟩
    unfold D delta
    linarith only [hg t ⟨ha.trans_lt ht.1,ht.2⟩,mul_pos (par_pos hc) ht'.1,g.p.pos t ht']
  rw [energyZ] at hu
  linarith only [hu]

theorem cost_common (f : Flight F) (g : Flight G) (hM : 0 < M) (hd : Low d) (hcd : c<d)
    (hf : Below f M c) (hg : Above g M d) (ha : M ≤ f.h) (hb : f.h < g.h) :
    energy g f.h+shift (delta c d) f.h ≤ energy g M-energy f M+shift (delta c d) M := by
  let D := delta c d
  have hh (x : ℝ) (hx : x ∈ Ioo M f.h) : F x < G x := by
    have hv := mul_pos (delta_pos hd hcd) (hM.trans hx.1)
    unfold delta at hv
    linarith only [hf _ hx,hg _ ⟨hx.1,hx.2.trans hb⟩,hv]
  have hr := Leg.compare_before (f.p.restrict hM.le le_rfl) (g.p.restrict hM.le hb.le)
      (le_refl (-1)) f.p_rest hh
  have hu : energy f M-energy g M-shift D M ≤ energy f f.h-energy g f.h-shift D f.h := by
    have hf' := (energyC f).mono (Icc_subset_Icc_left hM.le)
    have hg' := (energyC g).mono (Icc_subset_Icc hM.le hb.le)
    apply inc ha ((hf'.sub hg').sub (shiftC D).continuousOn)
    intro x hx
    have h₀ : x ∈ Ioo 0 f.h := ⟨hM.trans hx.1,hx.2⟩
    have h₁ : x ∈ Ioo 0 g.h := ⟨h₀.1,hx.2.trans hb⟩
    refine ⟨_,((energyD f h₀).fun_sub (energyD g h₁)).fun_sub (shiftD D x),?_⟩
    have he : f.p.speed x < g.p.speed x := hr x hx
    unfold D delta
    linarith only [he,hf x hx,hg x ⟨hx.1,h₁.2⟩]
  rw [energyZ] at hu
  linarith only [hu]


structure Range (f : Flight F) (g : Flight G) (M E c d : ℝ) : Prop where
  height : 0 < M
  amplitude : 0 < E
  inner : Low c
  outer : Low d
  lift : c < d
  first : base M E f
  second : base M E g
  below : Below f M c
  above : Above g M d

def energyCap (M E c d : ℝ) := Real.sqrt (M^2+8*E*Real.sqrt M/delta c d)
def cap (M E L c d : ℝ) := max (timeCap M L c d) (energyCap M E c d)

theorem energy_cap {f : Flight F} {g : Flight G} (r : Range f g M E c d)
    (h : f.p.speed 0=g.p.speed 0) (ht : f.h < g.h) : g.h ≤ energyCap M E c d := by
  have hu := r.height
  have he := r.amplitude
  have hp := delta_pos r.outer r.lift
  by_cases hm : g.h ≤ M
  · refine hm.trans (Real.le_sqrt_of_sq_le ?_)
    linarith only [show 0 ≤ 8*E*Real.sqrt M/delta c d by positivity]
  have hm' := (lt_of_not_ge hm).le
  have hh := cost_initial f g he hu r.first r.second h ht
  have hz : shift (delta c d) g.h ≤ shift (delta c d) M+cover E M := by
    rcases le_total M f.h with hx|hx
    · rw [min_eq_left hx] at hh
      linarith only [hh,cost_common f g hu r.outer r.lift r.below r.above hx ht,
        cost_high g hu r.inner r.above hx ht.le]
    rw [min_eq_right hx,energyZ,zero_add] at hh
    linarith only [hh,cost_low g he r.second f.h_pos hx hm',
      cost_high g hu r.inner r.above le_rfl hm']
  apply Real.le_sqrt_of_sq_le
  unfold shift cover at hz
  field_simp
  linarith only [hz]

/-- Equal launch alone suffices. The initial time required
    in the bound pertains only to the larger slope. -/
theorem both {f : Flight F} {g : Flight G} (r : Range f g M E c d)
    (h : f.p.speed 0=g.p.speed 0) (ht : f.duration ≤ g.duration)
    (hs : initial g M ≤ L) :
    max f.h g.h ≤ cap M E L c d := by
  rcases le_or_gt g.h f.h with h₀|h₁
  · rw [max_eq_left h₀]
    exact (time_cap f g r.inner r.outer r.lift r.height r.below r.above h₀ ht hs).trans
      (le_max_left _ _)
  rw [max_eq_right h₁.le]
  exact (energy_cap r h h₁).trans (le_max_right _ _)

end ChamberFlightBound
