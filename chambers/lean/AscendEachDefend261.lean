import AscendEachGlow261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

namespace Glow
open FlatSheet.Mark (pivot)
variable {b : FlatSheet.Mark p} {H : Signed (field (model p)) (vertex p)} {v w : Base} {R : ℝ}
theorem Test.displacement (h : Test b H (r,v)) (hr : 0<r) :
    D (fit p v) (b.map v) r=(r*C b H (r,v))*Z b H (r,v) := by
  calc
    _ = r*b.scaled H (r,v) := (h.hit hr).2
    _ = _ := by rw [h.scaled,mul_assoc]

/-- On a fixed small interval, the corrected tilt strictly decreases
    the radial derivative of the divided displacement. This prevents
    new contacts to either side of the preserved root. -/
theorem defend (h : Strong (fit p v)) (hs : Cross (fit p v) (b.map v) s)
    (hi : s≤R) (hz : b.scaled H (s,w)=b.scaled H (s,v))
    (hu : ∀t∈Icc 0 R,Test b H (t,v) ∧ Test b H (t,w) ∧ T b H (t,w)<T b H (t,v)) :
    0<height p w ∧ ∀r∈Ioo 0 R,¬unitAt (fit p w) (b.map w) r := by
  have hp := hs.ray.pos
  have h₀ : s∈Icc 0 R := ⟨hp.le,hi⟩
  obtain ⟨hv,hw,ht⟩ := hu s h₀
  have h₁ := hv.root hs
  have h₂ : Z b H (s,w)=0 := by
    rw [hw.scaled,hv.scaled,h₁.1,mul_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hw.scale.ne'
  let f := fun r=>Z b H (r,w)-Z b H (r,v)
  have he : f s=0 := by simp [f,h₁.1,h₂]
  have hd : StrictAntiOn f (Icc 0 R) := by
    have hy (r : ℝ) (hr : r∈Icc 0 R) := ((hu r hr).2.1.rate).fun_sub (hu r hr).1.rate
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y hr=>(hy y hr).continuousAt.continuousWithinAt)
    intro y hr
    have hi := interior_subset hr
    rw [interior_Icc] at hr
    rw [(hy _ hi).deriv]
    exact sub_neg.mpr (mul_lt_mul_of_pos_left (hu y hi).2.2 hr.1)
  have hstart : 0<height p v := (height_eq h.toLargerSide.hp).symm.trans_gt h.top
  have hg := hd ⟨le_rfl,hp.le.trans hi⟩ h₀ hp
  rw [he] at hg
  have hv' : height p v<height p w := by simpa [f,Z,sub_pos] using hg
  refine ⟨hstart.trans hv',?_⟩
  intro r hr hn
  have ha := Ioo_subset_Icc_self hr
  obtain ⟨hl,hu',he'⟩ := hu r ha
  have hb := hu'.root hn.1
  have hc := mul_pos hr.1 hl.scale
  have hk : D (fit p v) (b.map v) s=0 := sub_eq_zero.mpr hs.fix
  rcases lt_trichotomy r s with hh|hh|hh
  · have hd := hd ha h₀ hh
    rw [he] at hd
    change 0<Z b H (r,w)-Z b H (r,v) at hd
    have hf : D (fit p v) (b.map v) r<0 := by
      rw [hl.displacement hr.1]
      exact mul_neg_of_pos_of_neg hc (by linarith only [hb.1,hd])
    exact (h.sign hs.zero hs.pos hh (fun t h' => ((hu t ⟨hr.1.le.trans h'.1,h'.2.trans hi⟩).1.hit
      (hr.1.trans_le h'.1)).1) hf.le).ne hk
  · subst r
    have dh := h.down hs
    rw [h₁.2] at dh
    have dy := neg_of_mul_neg_right dh (mul_pos (sq_pos_of_pos hp) hv.scale).le
    have hz := mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hp) hw.scale) (ht.trans dy)
    exact hz.ne (hb.2.symm.trans hn.2)
  have hd := hd h₀ ha hh
  rw [he] at hd
  change Z b H (r,w)-Z b H (r,v)<0 at hd
  have hf : 0<D (fit p v) (b.map v) r := by
    rw [hl.displacement hr.1]
    exact mul_pos hc (by linarith only [hb.1,hd])
  exact (h.sign hs.zero hs.pos hh (fun t h' => ((hu t ⟨hp.le.trans h'.1,h'.2.trans hr.2.le⟩).1.hit
    (hp.trans_le h'.1)).1) hk.le).not_ge hf.le
end Glow

end Chambers.Ascend.Duets.OneEach
