import AscendDuneArchHook261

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

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

def Side (p:Params):=1/3<p.q ∧ p.A<largeRadius p
theorem Side.strength (h:Side p) (hu:Sun p):Focused.strength p<5:=by
  have hv:=h.2
  have hh:=hu.left
  rw [radius hu,lt_div_iff₀ (by positivity)] at hv
  unfold Focused.strength;linarith only [hv]

theorem cup_sign (h:Rest p) (hp:Side p) (hs:Ascend.score p=0):
    Hopf.first (model p) (vertex p)=0 ∧ Hopf.second (model p) (vertex p)>0:=by
  have he:=h.first
  rw [hs,mul_zero] at he
  have hz:=(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h.freq_pos.ne')
  refine ⟨hz,?_⟩
  have ht:=h.second hz (mul_pos (sub_pos.mpr (hp.strength h.toSun)) (show (0:ℝ)<1 by norm_num))
  linarith only [ht]

open FourCycles.Focus.General in
theorem cup_near (h:Rest (param v)) (hp:Side (param v)) (hs:Ascend.score (param v)=0):
    ∀ᶠw in 𝓝 v,Rest (param w)→∃r>0,Duets.Stem (param w) (vertex (param w)) r ∧ Δ (param w) (vertex (param w)) r>0:=by
  let p:=param v
  have ht:=Hopf.zeroTrace ((trace ..).symm.trans h.weak) ((determinant ..).symm.trans_gt h.positive)
  obtain ⟨hz,hs⟩:=cup_sign h hp hs
  have hd : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Hopf.first] using hz
  have := ht.wpos
  let P := order ht (F6 _ hd) hs.ne'
  have hP : P.c>0 := mul_pos (by positivity) hs
  obtain ⟨H⟩ := ht.sectionFlow
  obtain ⟨R,hR,hg⟩ := FourCycles.Confinement.prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩ := Hopf.stable_test P ht (mul_pos hP (show (0:ℝ)<1 by norm_num)) hR
  let a := fun w => (model (param w),vertex (param w))
  have ha : Tendsto a (𝓝 v) (𝓝 (model p,vertex p)) :=
    ((Shelf.works h.left).prodMk (Shelf.vertex_good h.left).continuousAt).tendsto
  filter_upwards [ha.eventually h₁,((Hopf.params.tendsto _).comp ha).eventually hg] with w hv hh hm
  have hv := hv ((evalu _ _).symm.trans hm.zero)
  simp only [Function.comp_apply,a,FourCycles.Flow.field_coefficients,model_field] at hh
  refine ⟨r,hr.1,?_,?_⟩
  · exact fun y hy => hh y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt hr.2) hm.zero hy.1
  simpa [a,Hopf.displacement,model_field] using hv


theorem cannot_cross (hc:Good (g t)) (he:(g t).α=0) (hs:Side (g t)) (ht:s<t)
    (hu:ContinuousAt (fun u=>codeP (g u)) t) (hv:ContinuousAt (fun u=>Ascend.score (g u)) t)
    (hb:∀u∈Ico s t,Near f (g u)∧Ascend.score (g u)<0):Ascend.score (g t)<0:=by
  have ha:∀ᶠu in 𝓝[<] t,Near f (g u)∧Ascend.score (g u)<0:=
    (show ∀ᶠu in 𝓝[<] t,u∈Ioo s t from Ioo_mem_nhdsLT ht).mono fun _ hh=>hb _ (Ioo_subset_Ico_self hh)
  have hk:Ascend.score (g t)≤0:=le_of_tendsto (hv.tendsto.mono_left nhdsWithin_le_nhds) (ha.mono fun _ h=>h.2.le)
  refine hk.lt_of_ne ?_
  intro hn
  have hr:Rest (param (codeP (g t))):=by simpa using hc.rest he
  have hl:=cup_near hr (by simpa) (by simpa)
  obtain ⟨u,⟨h,hg⟩,hn⟩:=(ha.and ((hu.eventually hl).filter_mono nhdsWithin_le_nhds)).exists
  rw [Shelf.recover] at hn
  obtain ⟨r,hr,hS,hD⟩:=hn h.toWeak.rest
  exact hD.not_ge (basement h.toGood h.pole hg h.touch hr hS)
end Arch

end Chambers.Ascend.Dune
