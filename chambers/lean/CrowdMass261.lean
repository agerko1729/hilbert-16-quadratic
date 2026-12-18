import CrowdMatch261

/-! The reduced density changes by an increasing
factor. Compare centre averages and complementary
tail averages separately. -/
open Set intervalIntegral
noncomputable section
namespace Chambers.Fence.Crowd
open Newton (mean mix)
variable {w : Binest.Data} {v d t : ℝ}

theorem mean_le {f g : ℝ→ℝ} {a b v u r s : ℝ}
    (hf : ∀x>0,ContinuousAt f x) (hg : ∀x>0,ContinuousAt g x) (ha : 0<a) (hb : 0<b) (hv : 0<v) (hu : 0<u)
    (h : ∀t∈Icc 0 1,r*f (mix a v t)≤s*g (mix b u t)) :
    r*mean f a v≤s*mean g b u := by
  unfold mean
  rw [←integral_const_mul,←integral_const_mul]
  refine integral_mono_on zero_le_one ((Newton.sample hf ha hv).const_mul r |>.intervalIntegrable_of_Icc zero_le_one)
    ((Newton.sample hg hb hu).const_mul s |>.intervalIntegrable_of_Icc zero_le_one) ?_
  intro t ht
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (h t ht) ht.1

def mass (w : Binest.Data) (d v : ℝ) := (v+d)/(v+w.B)
theorem density_eq (h : Roots w) (hv : 0<v) (d : ℝ) :
    density (closer w d) v=mass w d v*density w v := by
  unfold density mass closer
  change w.q*(1+d/v)/power w v^2=_
  field_simp [(add_pos hv h.B).ne',(power_pos _ hv).ne']
theorem well_eq (h : Roots w) (hv : 0<v) (d : ℝ) : well (closer w d) v=mass w d v*well w v := by
  unfold well;rw [density_eq h hv];unfold closer;ring
theorem lip_eq (h : Roots w) (hv : 0<v) (d : ℝ) : lip (closer w d) v=mass w d v*lip w v := by
  unfold lip;rw [density_eq h hv];unfold closer;ring

namespace Roots
variable (h : Roots w)
include h
theorem tail_pos (hv : v∈Ioc w.A w.X) : 0<tail w v := by
  have hu (s : ℝ) (hs : s∈Icc 0 1) : 0<Crowd.lip w (mix w.X v s) := h.lip
    ⟨hv.1.trans_le (Newton.mix_ge hs hv.2 le_rfl),Newton.mix_le hs le_rfl hv.2⟩
  exact integral_pos zero_lt_one (Newton.sample (lip_cont _) h.X (h.A.trans hv.1))
    (fun s hs=>(mul_pos hs.1 (hu s (Ioc_subset_Icc_self hs))).le)
    ⟨1,right_mem_Icc.mpr zero_le_one,mul_pos zero_lt_one (hu _ (right_mem_Icc.mpr zero_le_one))⟩

variable (hd : d∈Ioc 0 w.B)
include hd
theorem rate_mass (hv : 0<v) : mass w d v∈Ioc 0 1 :=
  ⟨div_pos (add_pos hv hd.1) (add_pos hv h.B),(div_le_one (add_pos hv h.B)).mpr (add_le_add_right hd.2 _)⟩
theorem mass_mono : MonotoneOn (mass w d) (Ioi 0) := by
  intro x hx y hy he
  apply (div_le_div_iff₀ (add_pos hx h.B) (add_pos hy h.B)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr he)]

theorem size_range (hv : v∈Ioc 0 w.X) {r s : ℝ}
    (ht : ∀z∈uIcc w.A v,mass w d z∈Icc r s) :
    (size (Crowd.closer w d) v)^2∈Icc (r*size w v^2) (s*size w v^2) := by
  let u := Crowd.closer w d
  have hu := h.closer hd.1
  have hm (t : ℝ) (ht' : t∈Icc 0 1) :
      Crowd.well u (mix w.A v t)∈Icc (r*Crowd.well w (mix w.A v t)) (s*Crowd.well w (mix w.A v t)) := by
    let z := mix w.A v t
    have hz := Newton.mix_pos ht' h.A hv.1
    have he := Newton.mix_le ht' h.ax.le hv.2
    have h₀ : 0≤Crowd.well w z :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (he.trans h.xy.le))) (h.density hz).le
    obtain ⟨hr,hs⟩ := ht z ⟨Newton.mix_ge ht' (min_le_left _ _) (min_le_right _ _),
      Newton.mix_le ht' (le_max_left _ _) (le_max_right _ _)⟩
    rw [well_eq h hz]
    exact ⟨mul_le_mul_of_nonneg_right hr h₀,mul_le_mul_of_nonneg_right hs h₀⟩
  have hl := mean_le (well_cont w) (well_cont u) h.A h.A hv.1 hv.1 (r:=r) (s:=1)
    (fun t ht=>by rw [one_mul];exact (hm t ht).1)
  have hr := mean_le (well_cont u) (well_cont w) h.A h.A hv.1 hv.1 (r:=1) (s:=s)
    (fun t ht=>by rw [one_mul];exact (hm t ht).2)
  unfold size
  rw [Real.sq_sqrt (hu.average hv).le,Real.sq_sqrt (h.average hv).le]
  exact ⟨by rwa [one_mul] at hl,by rwa [one_mul] at hr⟩

theorem tail_range (hv : v∈Ioc w.A w.X) :
    tail (Crowd.closer w d) v∈Icc (mass w d v*tail w v) (tail w v) := by
  let u := Crowd.closer w d
  have hp := h.A.trans hv.1
  have hm (t : ℝ) (ht : t∈Icc 0 1) :
      Crowd.lip u (mix w.X v t)∈Icc (mass w d v*Crowd.lip w (mix w.X v t)) (Crowd.lip w (mix w.X v t)) := by
    have he := Newton.mix_ge ht hv.2 le_rfl
    have hz := hp.trans_le he
    have hi := (h.lip ⟨hv.1.trans_le he,Newton.mix_le ht le_rfl hv.2⟩).le
    rw [lip_eq h hz]
    exact ⟨mul_le_mul_of_nonneg_right (h.mass_mono hd hp hz he) hi,mul_le_of_le_one_left hi (h.rate_mass hd hz).2⟩
  have hl := mean_le (lip_cont w) (lip_cont u) h.X h.X hp hp (r:=mass w d v) (s:=1)
    (fun t ht=>by rw [one_mul];exact (hm t ht).1)
  have hr := mean_le (lip_cont u) (lip_cont w) h.X h.X hp hp (r:=1) (s:=1)
    (fun t ht=>by rw [one_mul,one_mul];exact (hm t ht).2)
  exact ⟨by rwa [one_mul] at hl,by rwa [one_mul,one_mul] at hr⟩
end Roots
end Chambers.Fence.Crowd
