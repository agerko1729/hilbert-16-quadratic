import AscendDuneGladeSummit261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open FourCycles.Focus.General
structure Burn (p:Params):Prop extends Focused p where
  warm:∃n,∃P:LyapOrder (field (model p)) (vertex p) n,P.c<0

theorem Summit.burn (h:Summit p):Burn p:=by
  let k:=h.toGood.rest h.pole
  have w:Focused p:=⟨⟨h.range,h.left,h.toSun.k_pos,h.pole,h.angle,h.away⟩,k.positive⟩
  have hz:=limit_first k h.fair
  have ht:=FlatSheet.focus_trace w
  have hd:D4 (mode (field (model p)) (vertex p))=0:=by simpa [Chambers.Hopf.first] using hz
  have:=ht.wpos
  rcases h.high.eq_or_lt with hs|hs
  · obtain ⟨ha,hv⟩:=w.third hz hs.symm
    exact ⟨w,_,order ht (F8 _ hd ha) hv.ne,mul_neg_of_pos_of_neg (by positivity) hv⟩
  have he:=k.second hz (mul_pos_of_neg_of_neg (sub_neg.mpr hs) (show (-1:ℝ)<0 by norm_num))
  have he:Chambers.Hopf.second (model p) (vertex p)<0:=by simpa using he
  exact ⟨w,_,order ht (F6 _ hd) he.ne,mul_neg_of_pos_of_neg (by positivity) he⟩

theorem BasePoint.burn (w:BasePoint p m) (ha:p.α=0) (hx:Cross p m x)
    (hd:0≤deriv (Δ p m) x):Burn p:=by
  have hf:Chambers.Hopf.first (model p) (vertex p)<0:=lt_of_not_ge fun he=>((w.focus ha).falls he hx).not_ge hd
  have ht:=FlatSheet.focus_trace (w.focus ha)
  have:=ht.wpos
  have hf:D4 (mode (field (model p)) (vertex p))<0:=by unfold Chambers.Hopf.first at hf;linarith only [hf]
  exact ⟨w.focus ha,_,order ht (F4 _) hf.ne,mul_neg_of_pos_of_neg (by positivity) hf⟩

theorem Burn.tiny (w:Burn p) (hX:0<x):
    ∀ᶠu in 𝓝 (model p,vertex p),∀q:Params,u.1=model q → 0<u.2.2 → q.field.eval u.2=0 →
      0<q.field.trace u.2 → ∃s,s<x∧Cross q u.2 s:=by
  have ht:=FlatSheet.focus_trace w.toFocused
  obtain ⟨_,P,hP⟩:=w.warm
  obtain ⟨H⟩:=ht.sectionFlow
  obtain ⟨R,hR,hg⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩:=Chambers.Hopf.stable_test P ht (mul_pos_of_neg_of_neg hP (show (-1:ℝ)<0 by norm_num)) (lt_min hR hX)
  have hQ:Continuous (fun u:Coeff×Plane=>4*det u.1 u.2-(tr u.1 u.2)^2):=by
    unfold det tr;fun_prop
  have he:0<4*det (model p) (vertex p)-(tr (model p) (vertex p))^2:=by
    rw [←trace,←determinant,w.toFocused.weak,zero_pow (by decide),sub_zero]
    exact mul_pos (by norm_num) w.toFocused.positive
  filter_upwards [h₁,(Chambers.Hopf.params.tendsto _).eventually hg,
    hQ.continuousAt.eventually_mem (Ioi_mem_nhds he)] with u h₁ hg he q eq hy hz hT
  rw [eq,←trace,←determinant] at he
  have hgood:u.2∈q.field.good:=⟨hz,sub_pos.mp he⟩
  have hv:=h₁ (by rw [eq,←evalu];exact hz)
  have hv:Δ q u.2 r<0:=by simpa [Chambers.Hopf.displacement,eq,model_field] using hv
  have hu:Duets.Stem q u.2 r:=by
    simp only [FourCycles.Flow.field_coefficients,eq,model_field] at hg
    exact fun y hy=>hg y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt (hr.2.trans_le (min_le_left _ _))) hz hy.1
  obtain ⟨v,hv',hS⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 r from Ioo_mem_nhdsGT hr.1).and
    ((source_sign hgood hT).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨z,hk,hh⟩:=intermediate_value_Icc' hv'.2.le (Duets.span_cont hz (hu.part hv'.1))
    ⟨hv.le,(hS (hu _ (Ioo_subset_Ioc_self hv'))).le⟩
  exact ⟨z,hk.2.trans_lt (hr.2.trans_le (min_le_right _ _)),hz,hy,hu _ ⟨hv'.1.trans_le hk.1,hk.2⟩,sub_eq_zero.mp hh⟩

end Glade

end Chambers.Ascend.Dune
