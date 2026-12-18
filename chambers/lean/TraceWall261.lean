import TraceFair261
import TestSides261

/-! The ordinary wall with two marked zeros and a
specified trace sign at each. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.TraceWall
open Chambers.Affine Wheel
abbrev S := Coeff × Plane × Plane
variable {f g : Coeff} {p q : Plane} {d e : ℝ}
structure At (f : Coeff) (p : Plane) (d : ℝ) : Prop where
  zero : vel f p=0
  sign : 0 ≤ d*tr f p
  pos : 0<det f p
  ne : d ≠ 0

structure Wall (f : Coeff) (p q : Plane) (d e : ℝ) : Prop where
  simple : SimpleZeros f
  infinity : ¬badInfinity f
  fair : Fair f
  first : At f p d
  other : At f q e
  distinct : p ≠ q
  weak : ∀ x ∈ TraceWall.weak f, x=p ∨ x=q

def locus (d e : ℝ) : Set S := {x | Wall x.1 x.2.1 x.2.2 d e}
def strict (x : S) : Prop := vel x.1 x.2.1=0 ∧ vel x.1 x.2.2=0 ∧ tr x.1 x.2.1 ≠ 0 ∧ tr x.1 x.2.2 ≠ 0

theorem Wall.near (h : Wall f p q d e) : ∀ᶠ v : S in 𝓝 (f,p,q), strict v → v.1 ∈ U := by
  have hl := leading_of_good_infinity h.infinity
  have hf := Zeros.finite hl h.simple
  obtain ⟨b,hb,hg⟩ := Zeros.exists_bijections hl h.simple
  have hk (x : Plane) (hx : x ∈ hf.toFinset) : ∀ᶠ g in 𝓝 f,
      det g (b x g) ≠ 0 ∧ (0 < det g (b x g) → tr g (b x g) = 0 → x=p ∨ x=q) := by
    have hz := hf.mem_toFinset.mp hx
    have hh := hb x hz
    have ht : Tendsto (fun g => (g,b x g)) (𝓝 f) (𝓝 (f,x)) := by
      simpa only [id_eq,hh.start] using (continuousAt_id.prodMk hh.continuous).tendsto
    have ha := Zeros.det_continuous.continuousAt (x:=(f,x))
    have htr := Zeros.tr_continuous.continuousAt (x:=(f,x))
    rcases lt_or_gt_of_ne (h.simple x hz) with hd|hd
    · filter_upwards [ht.eventually (ha.eventually_lt_const hd)] with g hg
      exact ⟨hg.ne,fun h => (hg.not_ge h.le).elim⟩
    by_cases he : tr f x = 0
    · filter_upwards [ht.eventually (ha.eventually_const_lt hd)] with g hg
      exact ⟨hg.ne',fun _ _ => h.weak _ ⟨hz,hd,he⟩⟩
    filter_upwards [ht.eventually (ha.eventually_const_lt hd),ht.eventually (htr.eventually_ne he)]
      with g hg hg'
    exact ⟨hg.ne',fun _ h => (hg' h).elim⟩
  let y : S := (f,p,q)
  have hp : Continuous (fun u : S => (u.1,u.2.1)) := by fun_prop
  have hq : Continuous (fun u : S => (u.1,u.2.2)) := by fun_prop
  filter_upwards [(continuous_fst.tendsto y).eventually (h.fair.and (hg.and ((Finset.eventually_all _).mpr hk))),
    (hp.tendsto y).eventually (hb _ h.first.zero).unique,(hq.tendsto y).eventually (hb _ h.other.zero).unique]
    with v hv hp hq ht
  apply hv.1
  rintro ⟨u,hu,he⟩
  obtain ⟨x,hx,rfl⟩ := hv.2.1.2.2 hu
  have he' := hv.2.2 _ (hf.mem_toFinset.mpr hx)
  rcases he with he | ⟨hd,htr⟩
  · exact he'.1 he
  change tr v.1 (b x v.1) = 0 at htr
  rcases he'.2 hd htr with rfl|rfl
  · rw [hp ht.1] at htr
    exact ht.2.2.1 htr
  rw [hq ht.2.1] at htr
  exact ht.2.2.2 htr

end Chambers.TraceWall
