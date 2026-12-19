import QuayEdge261
import SctJumpDown261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Limit
open Trident (Sound)
variable {S:Set Space}
theorem room (h:Sound p m):Corners.Room (model p) m:=
  ⟨Corners.ChamberTag h.dn (h.toArea.negative_C h.dn) rfl rfl rfl,(evalu ..).symm.trans h.mark,
    h.det.trans_eq (Ascend.determinant ..)⟩
theorem upper (hs:SimpleZeros f) (hi:¬badInfinity f):LocalUpper f S:=by
  refine ⟨cardinal_fixed (Zeros.finite (leading_of_good_infinity hi) hs) hi,?_⟩
  intro p hp _ hn
  rcases hp.1.2.eq_or_lt with he|hw
  · have hh:p=(p.1,0):=Prod.ext rfl he.symm
    rw [hh] at hp ⊢
    exact Local.equator hi hp
  exact Local.interior_of_hyp hp (hs _ (finite_zero hw.ne' hp.2).2) (fun h e=>hn ⟨hp,hw,h,e⟩) hw
theorem negative_upper (hs:SimpleZeros f) (hi:¬badInfinity f):LocalUpper (-f) S:=by
  refine upper ?_ (Node.neg_infinity hi)
  intro p hp
  rw [←neg_one_smul ℝ f,vel,smul_hom,neg_one_smul,neg_eq_zero] at hp
  rw [←neg_one_smul ℝ f,smul_det]
  exact mul_ne_zero (by norm_num) (hs p hp)
def band (p:Params) (r:ℝ):Set Space:= {w | 0≤w.1.2 ∧
    0≤w.1.1-Oblique.plus p*w.1.2+(r-Oblique.f p (Oblique.plus p))*w.2}
theorem closed:IsClosed (band p r):=by
  exact (isClosed_le continuous_const continuous_fst.snd).inter (isClosed_le continuous_const
    ((continuous_fst.fst.sub (continuous_const.mul continuous_fst.snd)).add (continuous_const.mul continuous_snd)))
theorem fits {z:Space} (hz:0<z.2):z∈band p r ↔ 0≤(affine z).2 ∧ -r≤Trident.Y p (affine z):=by
  change _ ∧ _ ↔ 0≤z.1.2/z.2 ∧ -r≤z.1.1/z.2-Oblique.plus p*(z.1.2/z.2)-Oblique.f p (Oblique.plus p)
  rw [le_div_iff₀ hz,zero_mul,le_sub_iff_add_le,←mul_div_assoc,←sub_div,le_div_iff₀ hz]
  apply and_congr Iff.rfl;constructor <;> intro h <;>linarith only [h]
def Sunny (p:Params) (r:ℝ):=∀z∈band p r,saddle (model p) z→0<z.2→0<tr (model p) (affine z)
theorem sunny (h:Sound p m) (hg:0<Trident.G p):∃ r> (0:ℝ),Sunny p r:=by
  have hi:∀ᶠ r in 𝓝 (0:ℝ),∀ z∈fixed (model p),z∈band p r→saddle (model p) z→0<z.2→0<tr (model p) (affine z):=by
    apply (upper (S:=univ) (room h).simple (room h).inf).finite.eventually_all.mpr
    intro z hz
    by_cases hh:Trident.Y p (affine z)<0
    · filter_upwards [eventually_lt_nhds (neg_pos.mpr hh)] with r hr hw _ h'
      linarith only [hr,((fits h').mp hw).2]
    refine Eventually.of_forall fun r hw hs h'=>?_ 
    have he:p.field.eval (affine z)=0:=(evalu ..).trans (finite_zero h'.ne' hz.2).2
    have hd:det (model p) (affine z)<0:=(hs.2.2.resolve_right (fun e=>h'.ne' e.1)).2
    have hn:affine z≠m:=by intro k;rw [k,←Ascend.determinant] at hd;exact h.det.asymm hd
    have hD:0<ChamberFlightRadius.euclid (affine z-m):=by
      apply Real.sqrt_pos.mpr;exact Affine.sq_pos (sub_ne_zero.mpr hn)
    rw [←Ascend.trace]
    exact Trident.slow h.toArea h.dn hg h.mark h.up h.det hD ⟨((fits h').mp hw).1,le_of_not_gt hh,le_rfl⟩ he
  obtain ⟨r,hr,hh⟩:=((show ∀ᶠ r in 𝓝[>] (0:ℝ),0<r from eventually_mem_nhdsWithin).and (hi.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,hr,fun z hz hs=>hh z ⟨hs.1,hs.2.1⟩ hz hs⟩
theorem Sunny.expands (h:Sunny p r) (hp:Sound p m):AffineLocal.Expands (model p) (band p r):=by
  have ht:leadingTag (model p)= -2:=(room hp).1
  refine ⟨by rw [ht];norm_num,?_⟩
  intro z hS hz hw
  have hv:Chambers.radial (model p) z=0 := by
    have hx:=congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Chambers.Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero]
  exact mul_pos hw (h z hS hz hw)

end Chambers.Quay
