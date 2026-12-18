import ShiftStep261

/-! A single periodic orbit prevents subsequent candidates
from extending past its rim during a vertical shift. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine

def decrease (f : Coeff) (d : ℝ) : Coeff := f-d • ![0,0,0,0,0,0,0,0,1,0,0,0]
theorem decrease_shift (f : Coeff) (d : ℝ) : Shift (decrease f d) f d := by
  intro p;ext <;> simp [decrease,vel,hom];ring
theorem decrease_lim (f : Coeff) : Tendsto (decrease f) (𝓝[>] (0:ℝ)) (𝓝 f) := by
  have h : Continuous (decrease f) := by unfold decrease;fun_prop
  simpa [decrease] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

variable {f g : Coeff} {H K : Set Plane} {p : Plane} {t r : ℝ}
    (b : Rail f) (c : Rail g) (h : Guard f H) (hr : RegularRim f H)
    (hh : Guard g K) (hs : ∀ p ∈ rim K, vel g p=0 → det g p<0)
    (hf : f ∈ Chambers.U) (hd : 0<det f 0) (ht : 0<tr f 0) (hc : (sizes f 0).2 ≤ 1)
    (hg : (zeros g).Finite) (hy : ∀ p, vel g p=0 → p.2=0 → 0 ≤ det g p)
    (hy' : ∀ p, vel f p=0 → p.2=0 → 0 ≤ det f p)
    (he : Shift g f t) (he' : 0<t)

include b c h hr hh hs hf hd ht hc hg hy hy' he he'
theorem no_extension (hp : p ∈ rim K) (hp' : r • p ∈ rim H) (hu : 0 < r) : 1 ≤ r := by
  by_contra! hn
  have hb : ∀ p ∈ rim H, vel f p=0 → det f p<0 := fun p hp he => (hr p hp he).elim
  have hnear : ∀ᶠ F in 𝓝 f, (zeros F).Finite ∧ 0<det F 0 ∧ 0<tr F 0 ∧ 0<spin F (r • p) ∧
      (vel F 0=0 → noPair F) := by
    have hs : Continuous (fun F => spin F (r • p)) := by unfold spin wedge vel hom;fun_prop
    have hdet : Continuous (fun F => det F 0) := by unfold det;fun_prop
    have htr : Continuous (fun F => tr F 0) := by unfold tr;fun_prop
    filter_upwards [open_U.mem_nhds hf,hdet.continuousAt.eventually_const_lt hd,
      htr.continuousAt.eventually_const_lt ht,hs.continuousAt.eventually_const_lt ((h.moving hp').resolve_right (hr _ hp')),
      noPair_near hf h.base hc] with k hu hd ht hs he
    exact ⟨Zeros.finite (regular_of_mem hu) (simple_of_mem hu),hd,ht,hs,he⟩
  obtain ⟨d,hpos,hd',hfin,hdet,htr,hspin,hpair⟩ :=
    (eventually_mem_nhdsWithin.and (((gt_mem_nhds he').filter_mono nhdsWithin_le_nhds).and
      ((decrease_lim f).eventually hnear))).exists
  change 0<d at hpos
  let k := decrease f d
  have h₀ : Shift k f d := decrease_shift f d
  have h₁ : Shift g k (t-d) := by
    intro p
    rw [eq_sub_of_add_eq (h₀ p).symm,he]
    ext <;> simp;ring
  have h₂ : vel k 0=0 := by simpa [h.base,show ((0,0):Plane)=0 from rfl] using (h₀ 0).symm
  have h₃ : Comparison k f H := b.part h hb hpos.le h₀
  have h₄ : Rotor k := inward_rotor h.toRotor ht h₂ hdet htr
    (Eventually.mono ((inner_open h.finiteSize.isClosed).mem_nhds h.origin) (fun _ hp => h₃ _ (subset_closure hp)))
  have h₅ := sub_pos.mpr hd'
  obtain ⟨I,hI,hi,hi'⟩ := h.produces ht ⟨h₂,hdet,htr⟩ h₃ hr hfin
    (fun _ hu hv => b.untouched h hb hpos h₀ hy' hu hv)
  obtain ⟨J,hJ,hj',hj⟩ := hh.between_orbit h₄ h (c.exits_on hh hs h₅.le h₁)
    (c.radial_push hh hs h₅ h₁ hy) h₃ hr hfin hg hp hu hn hp' hspin
  have heq := hpair h₂ ⟨hI,hi⟩ ⟨hJ,hj⟩
  rw [←heq] at hj'
  obtain ⟨u,hu,hv⟩ := h.hit_in h₄ hI hi' hi (fun _ ha hc => b.enters_off h hb hpos h₀ hr ha hc)
  exact hj' hu hv

end Chambers.Wheel.Rail
