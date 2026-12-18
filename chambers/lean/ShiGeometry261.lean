import Transverse261
import Retain261

/-! Affine equilibrium and saddle-chain geometry of the pinned
Shi example. The horizontal coordinate is Shi's y. A tilted
line between the two foci is transverse, including at infinity. -/
open Set Function
noncomputable section
namespace Chambers.ShiGeometry
open FourCycles.Shi (a b ν δ ε)

def base : Coeff := ![0,ν,1,-ν,-b,1,0,-1,ν,1,a,-10]

theorem spec : field base = FourCycles.Shi.field := rfl

theorem delta_neg : delta base < 0 := by
  norm_num [delta,Binary.delta,base,ν,a,b,δ,ε]

theorem resultant_neg : leadResultant base < 0 := by
  norm_num [leadResultant,Binary.resultant,base,ν,a,b,δ,ε]

theorem good_infinity : ¬badInfinity base :=
  infinity_regular ((leading_polynomial _).mpr (.inl resultant_neg.ne)) delta_neg.ne

theorem one_angle : angularTag base = 1 := by
  change (if 0 < delta base then 3 else 1) = 1
  rw [ite_eq_right delta_neg.not_gt]

theorem tags : Affine.sigma base = 1 ∧ leadingTag base = 2 := by
  refine ⟨by simp [Affine.sigma,one_angle],?_⟩
  norm_num [leadingTag,Binary.leadingClass,Binary.orient,Binary.resultant,base,ν,a,b,δ,ε]

private theorem positive {r t u x y : ℝ} (h : 0 < r) (hd : t^2 < 4*r*u)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < r*x^2+t*x*y+u*y^2 := by
  by_cases he : y = 0
  · rw [he]; simpa using mul_pos h (sq_pos_of_ne_zero (hne.resolve_right (not_not.mpr he)))
  have hpos := mul_pos (sub_pos.2 hd) (sq_pos_of_ne_zero he)
  have he' : 0 < (4*r)*(r*x^2+t*x*y+u*y^2) := by
    linarith only [hpos,sq_nonneg (2*r*x+t*y)]
  exact pos_of_mul_pos_right he' (mul_nonneg (by norm_num) h.le)

private def k := (1+ν^2)/(b-ν*a)
private def m := (1-10*ν)/(b-ν*a)

theorem equilibria {p : Plane} (hp : vel base p = 0) : p = 0 ∨ p = (1,0) := by
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  simp [vel,hom,base] at hx hy
  have he : p.2*((1+ν^2)+(1-10*ν)*p.2-(b-ν*a)*p.1) = 0 := by
    linear_combination hx + ν*hy
  rcases mul_eq_zero.1 he with h | h
  · rw [h] at hy
    have he : p.1*(p.1-1) = 0 := by linarith only [hy]
    rcases mul_eq_zero.1 he with he|he
    · exact .inl (Prod.ext he h)
    · exact .inr (Prod.ext (sub_eq_zero.1 he) h)
  have h0 : b-ν*a ≠ 0 := by norm_num [ν,a,b,δ,ε]
  have he' : p.1 = k+m*p.2 := by
    unfold k m
    field_simp
    linarith only [h]
  rw [he'] at hy
  let r := 10 - m^2 - a*m
  let t := m - ν - 2*k*m - a*k
  let u := k-k^2
  have hd : 0 < r ∧ t^2 < 4*r*u := by norm_num [r,t,u,k,m,ν,a,b,δ,ε]
  have hh := positive (x:=p.2) (y:=1) hd.1 hd.2 (.inr one_ne_zero)
  unfold r t u at hh
  linarith only [hy,hh]

theorem foci {p : Plane} (hp : vel base p = 0) : 0 < det base p ∧ tr base p ≠ 0 := by
  rcases equilibria hp with rfl|rfl <;> norm_num [det,tr,base,ν,a,b,δ,ε]

theorem good_finite : ¬badFinite base := by
  rintro ⟨p,hp,h|h⟩
  · exact (foci hp).1.ne' h
  · exact (foci hp).2 h.2

def test : Space →L[ℝ] ℝ where
  toFun z := z.1.1 - z.1.2/100 - z.2/25
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring
  cont := by fun_prop

theorem crossing (z : Space) (hz : z ∈ disk) (he : test z = 0) :
    0 < test (compact base z) := by
  change z.1.1 - z.1.2/100 - z.2/25 = 0 at he
  let n := (1/100:ℝ)
  let d := (1/25:ℝ)
  let r := 1+(10-b)*n-(a+ν)*n^2-n^3
  let t := 1-b*d-2*ν*n*d-a*n*d+(1-2*d)*n^2
  let u := (ν+n)*d*(1-d)
  have hd : 0 < r ∧ t^2 < 4*r*u := by norm_num [r,t,u,n,d,ν,a,b,δ,ε]
  have hx : z.1.1 = z.1.2/100 + z.2/25 := by linarith only [he]
  have hn : z.1.2 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! h
    simp [disk,hx,h.1,h.2] at hz
  have heq : test (compact base z) = r*z.1.2^2 + t*z.1.2*z.2 + u*z.2^2 := by
    unfold r t u n d
    change (compact base z).1.1 - (compact base z).1.2/100 - (compact base z).2/25 = _
    simp [compact,hom,base,hx]
    ring
  rw [heq]
  exact positive hd.1 hd.2 hn

theorem no_circuit : ¬circuit base := by
  apply Equator.transverse_excludes (L := test) _ _ crossing
  · rw [count_dirs delta_neg.ne,one_angle]; norm_num
  · intro p hp
    rcases hp.2.2 with h|h
    · exact ((foci (finite_zero h.1.ne' hp.2.1).2).1.not_gt h.2).elim
    · exact h.1

end Chambers.ShiGeometry
