import SingleDepth261
import SingleRecode261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Hub
variable {g j x y a X Y b : ℝ}
theorem Fill.move (h : Fill g j x y a) (hx : x≤X) (hr : X<Y) (hm : X<1)
    (hy : Y≤y) (hz : 0<X+Y+j-2) : Fill g j X Y (a*y/Y) := by
  have hxl := h.l.trans_le hx
  have hu := hxl.trans hr
  have he := div_mul_cancel₀ (a*y) hu.ne'
  have k : Cup g j X Y := ⟨h.unit,h.pos,h.polar,hxl,hr,hm,hz⟩
  have hv := (tall_iff h.toCup).mp h.tall
  have ha := zero_lt_one.trans hv.1
  have hp : a≤a*y/Y := (le_div_iff₀ hu).mpr (mul_le_mul_of_nonneg_left hy ha.le)
  refine ⟨k,(tall_iff k).mpr ⟨hv.1.trans_le hp,hv.2.trans_le ?_⟩⟩
  rw [show 4*(1+j)*(a*y/Y)*X*Y=4*(1+j)*a*X*y by linear_combination 4*(1+j)*X*he]
  have hj := h.pos
  have hy' := hu.trans_le hy
  gcongr

def ballast (j x y a : ℝ) := (1-x/y)/(1+x*z j x y a)
theorem Fill.identity (h : Fill g j x y a) :
    test j x y a=y-x+(a*y-y)*ballast j x y a := by
  have hy := (h.l.trans h.r).ne'
  have hz := (add_pos zero_lt_one (mul_pos h.l h.z₀)).ne'
  unfold test ballast;field_simp

theorem Fill.dips (h : Fill g j x y a) (k : Fill g j x Y b) (hy : Y≤y) (hb : b*Y=a*y) :
    test j x Y b≤test j x y a := by
  have hu := k.l.trans k.r
  have hv := h.l.trans h.r
  have ha : a≤b := le_of_mul_le_mul_right (by rw [hb];exact mul_le_mul_of_nonneg_left hy (zero_lt_one.trans h.ht).le) hu
  have he : z j x y a ≤ z j x Y b := by
    unfold z
    have hs := k.span
    have hh : 0≤b+j-1 := by linarith only [k.ht,h.pos]
    gcongr
  have hm := (add_pos zero_lt_one (mul_pos h.l h.z₀))
  have hn : 0≤1-x/y := sub_nonneg.mpr ((div_lt_one hv).mpr h.r).le
  have hc : ballast j x Y b ≤ ballast j x y a := by
    have hx := h.l
    unfold ballast;gcongr
  have hf : ballast j x Y b≤1 := by
    apply hc.trans
    exact (div_le_one hm).mpr (by linarith only [div_pos h.l hv,mul_pos h.l h.z₀])
  rw [k.identity,h.identity,hb]
  have ht := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (le_mul_of_one_le_left hv.le h.ht.le))
  have hk := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hy)
  linarith only [ht,hk]

theorem Fill.low (h : Fill g j x y a) (ht : test j x y a≤cap j x)
    (hY : x<Y) (hy : Y≤y) (hh : 0<x+Y+j-2) :
    JoinedIn Twin.Pair.mixed (make g j x y a).boat (make g j x Y (a*y/Y)).boat := by
  let w := Binest.Simul.mix y Y
  have hu (t) (hs : t∈unitInterval) : w t∈Icc Y y := by
    unfold w Binest.Simul.mix
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hy)]
    linarith only [mul_nonneg hs.1 (sub_nonneg.mpr hy)]
  have hp (t) (hs : t∈unitInterval) := (h.l.trans hY).trans_le (hu t hs).1
  have hv := cross (g:=g) (fun _ => j) (fun _ => x) w (fun t => a*y/w t)
    (fun t ht => ⟨continuousAt_const,continuousAt_const,(Binest.Simul.blending _ _).continuousAt,
        continuousAt_const.div (Binest.Simul.blending _ _).continuousAt (hp t ht).ne'⟩)
    (fun t hs => by
      obtain ⟨hl,hr⟩ := hu t hs
      have k := h.move le_rfl (hY.trans_le hl) h.mid hr (by linarith only [hh,hl])
      exact ⟨k,.inr (k.node_iff.mpr ((h.dips k hr (div_mul_cancel₀ _ (hp t hs).ne')).trans ht))⟩)
  simpa [w,Binest.Simul.start,Binest.Simul.finish,(h.l.trans h.r).ne'] using hv
end Chambers.Flank.Hub