import QuayFit261
import QuayValley261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)

theorem beta (v:Site) (t:ℝ):(decode (lane v t)).β=(decode v).β+t/(1+(decode v).A):=by
  rw [Sct.Jump.Reed.shifted,Drive.shifted_β,Sct.Jump.Reed.ONE,mul_one]
theorem growth (v:Site) (t:ℝ):Trident.G (decode (lane v t))=Trident.G (decode v)+t:=by
  let p:=decode v
  change p.j+t+Oblique.f p (Oblique.plus p)*(1-p.A+p.q*Oblique.f p (Oblique.plus p))-Oblique.plus p*p.A*p.t=Trident.G p+t
  unfold Trident.G;ring
theorem Fit.slide (h:Fit (decode v)) (ht:t∈Icc 0 (edge v)):Fit (decode (lane v t)):=by
  have hv:=add_pos zero_lt_one h.pos
  have hi:Index (decode (lane v t)):=⟨h.low,h.high,h.ne,h.force,h.theta⟩
  refine ⟨hi,h.dn,h.cc,h.pos,h.strength,?_,?_,?_,?_⟩
  · rw [alpha];exact div_nonneg (sub_nonneg.mpr ht.2) hv.le
  · rw [beta];exact h.back.trans_le (le_add_of_nonneg_right (div_nonneg ht.1 hv.le))
  · rw [beta,alpha,sub_div,←show (decode v).α=edge v/(1+(decode v).A) from rfl,show ∀b c d:ℝ,b+c+(d-c)=b+d by intros;ring]
    exact h.cut
  rw [growth];exact add_pos_of_pos_of_nonneg h.sun ht.1

theorem Initial.shift (h:Initial v) (ht:t∈Icc 0 (edge v)):Shore (lane v t):=by
  obtain ⟨m,hm,hl⟩:=h.here
  have hh:=h.fit.slide ht
  refine ⟨hh,seeks hh.area hh.dn hm.up ?_ ?_ ?_⟩
  · exact le_of_not_gt fun hn=>hl.not_gt ((Crest.up_trace hm.toArea hm.mark hm.up).mpr hn)
  · have hz:=axis_zero hm.toArea hm.mark
    exact neg_of_mul_pos_right (hz.2.2.2.1 ▸ hm.det) (neg_nonpos.mpr hm.up.le)
  rw [value,(axis_zero hm.toArea hm.mark).2.2.1,zero_add];exact ht.1
theorem Initial.step (h:Initial v) (ht:t∈Ico 0 (edge v)):Initial (lane v t):=by
  refine ⟨h.shift (Ico_subset_Icc_self ht),?_⟩
  rw [alpha];exact div_pos (sub_pos.mpr ht.2) (add_pos one_pos h.fit.pos)

end Chambers.Quay
