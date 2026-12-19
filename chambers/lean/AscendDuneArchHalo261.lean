import AscendDuneArchPower261
import AscendDunePhase261
import AscendBasinSigns261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

theorem Peak.strength (h:Peak p) (hu:Sun p):5<Focused.strength p:=by
  have hv:=h.2
  have hh:=hu.left
  rw [radius hu,div_lt_iff₀ (by positivity)] at hv
  unfold Focused.strength;linarith only [hv]

theorem quintic_sign (h:Rest p) (hp:Peak p) (hs:Ascend.score p=0):
    Hopf.first (model p) (vertex p)=0 ∧ Hopf.second (model p) (vertex p)<0:=by
  have he:=h.first
  rw [hs,mul_zero] at he
  have hz:=(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h.freq_pos.ne')
  refine ⟨hz,?_⟩
  have ht:=h.second hz (mul_pos_of_neg_of_neg (sub_neg.mpr (hp.strength h.toSun)) (show (-1:ℝ)<0 by norm_num))
  linarith only [ht]

open FourCycles.Focus.General in
theorem dip_near (h:Rest (param v)) (hp:Peak (param v)) (hs:Ascend.score (param v)=0):
    ∀ᶠw in 𝓝 v,Rest (param w)→∃r>0,Duets.Stem (param w) (vertex (param w)) r ∧ Δ (param w) (vertex (param w)) r<0:=by
  let p:=param v
  have ht:=Hopf.zeroTrace ((trace ..).symm.trans h.weak) ((determinant ..).symm.trans_gt h.positive)
  obtain ⟨hz,hs⟩:=quintic_sign h hp hs
  have hd : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Hopf.first] using hz
  have := ht.wpos
  let P := order ht (F6 _ hd) hs.ne
  have hP : P.c<0 := mul_neg_of_pos_of_neg (by positivity) hs
  obtain ⟨H⟩ := ht.sectionFlow
  obtain ⟨R,hR,hg⟩ := FourCycles.Confinement.prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩ := Hopf.stable_test P ht (mul_pos_of_neg_of_neg hP (show (-1:ℝ)<0 by norm_num)) hR
  let a := fun w => (model (param w),vertex (param w))
  have ha : Tendsto a (𝓝 v) (𝓝 (model p,vertex p)) :=
    ((Shelf.works h.left).prodMk (Shelf.vertex_good h.left).continuousAt).tendsto
  filter_upwards [ha.eventually h₁,((Hopf.params.tendsto _).comp ha).eventually hg] with w hv hh hm
  have hv := hv ((evalu _ _).symm.trans hm.zero)
  simp only [Function.comp_apply,a,FourCycles.Flow.field_coefficients,model_field] at hh
  refine ⟨r,hr.1,?_,?_⟩
  · exact fun y hy => hh y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt hr.2) hm.zero hy.1
  simpa [a,Hopf.displacement,model_field] using hv

theorem upper_dip (h:Rest p) (hs:0<Ascend.score p) (hy:0<y)
    (hd:Duets.Stem p (vertex p) y) (he:Δ p (vertex p) y<0):∃x,Cross p (vertex p) x:=by
  have hp:0<Hopf.first (model p) (vertex p) :=
    pos_of_mul_pos_right (h.first.trans_gt (mul_pos h.pos hs)) (pow_nonneg h.freq_pos.le 3)
  obtain ⟨L,hL,hv⟩:=Basin.positive_test ((evalu ..).symm.trans h.zero)
    ((trace ..).symm.trans h.weak) ((determinant ..).symm.trans_gt h.positive) hp hy
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hL.2.le (Duets.span_cont h.zero (hd.part hL.1))
    ⟨he.le,hv.le⟩
  exact ⟨x,h.zero,h.pos,hd _ ⟨hL.1.trans_le hx.1,hx.2⟩,sub_eq_zero.mp he⟩

def Ahead (p:Params):=Good p→Peak p→p.α=0→p.θ<0→¬Nonempty (Flight p)
theorem ahead (h:Rest p) (hp:Peak p) (hs:Ascend.score p=0):∀ᶠw in 𝓝 (codeP p),Ahead (param w):=by
  have hh:Rest (param (codeP p)):=by simpa
  filter_upwards [dip_near hh (by simpa) (by simpa)] with w hw hu hp hv ht
  have hr:=hu.rest hv
  rcases le_or_gt (Ascend.score (param w)) 0 with he|he
  · exact soft hr ht ((hp.guarded hu.toSun).benign hu.toSun) he
  obtain ⟨r,hr',hS,hT⟩:=hw hr
  obtain ⟨x,hx⟩:=upper_dip hr he hr' hS hT
  exact (hu.toSun.well ht hu.pure (m:=vertex (param w)) hu.pos hr.zero).free_of_flight hu.pure
    ⟨x,hx,fun y _ hy=>terminal_falls hr ht he.le y hy⟩
end Arch

end Chambers.Ascend.Dune
