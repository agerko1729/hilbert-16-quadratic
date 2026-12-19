import SkiesAshHeld261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

namespace March
variable {a:ℝ}

variable {c b:ℝ}
theorem cast_θ (p:Params) (c a b:ℝ):(cast p c a b).θ=c-p.C+p.θ:=by unfold cast Params.θ Params.k;dsimp;ring
theorem cast_grade (p:Params) (c a b:ℝ):grade (cast p c a b)=(p.q*a-p.k)*b+p.k*(1+a)^2*(c-p.C+p.θ):=by
  unfold grade Shelf.power
  rw [cast_θ]
  unfold Shelf.red cast E Params.t Params.k;dsimp;ring
theorem sprout (h:Bank p) (hg:grade p=0) (hp:5<Focused.strength p) (hv:At v (code p))
    (hc:Hopf.Clean (model p) (vertex p)):
    ∀ᶠ z in 𝓝 (code p),(form z).j=Ascend.ceiling (form z) (form z).A (form z).e→
      Larch.Angle (form z)→0<grade (form z)→Sap (matchAt v z) (form z):=by
  obtain ⟨y,hy⟩:=shelter h hg hp hc
  filter_upwards [h.spring,hy,holds_near h hv] with z hz he hv hh ht hg
  exact (he (hz hh)).sap ⟨hz hh,hv (hz hh),ht,hg⟩
def push (p:Params) (t:ℝ):=cast p p.C p.A (p.β-t)
theorem push_lim (h:Bank p):Tendsto (fun t=>code (push p t)) (𝓝[>] 0) (𝓝 (code p)):=by
  have hc:Continuous (fun t=>code (push p t)):=by unfold push cast E code base;fun_prop
  have ht:=hc.tendsto' 0 (code p) (by rw [push,sub_zero,align h.toRest])
  exact ht.mono_left nhdsWithin_le_nhds
theorem plump (h:Clear v p):∀ᶠ t in 𝓝[>] (0:ℝ),Sap (matchAt v (code (push p t))) (push p t):=by
  filter_upwards [(push_lim h.tree).eventually (sprout h.tree h.grade h.power (starts h.tree h.act) h.clean),
    self_mem_nhdsWithin] with t ht hh
  refine ht rfl (.inr h.bright) ?_
  change 0<grade (push p t)
  rw [push,cast_grade]
  have he:=h.grade
  rw [h.tree.grade,score] at he
  linarith only [he,mul_pos (sub_pos.mpr ((lt_div_iff₀ h.tree.left).mp (interval h))) hh]
def backstep (p:Params) (t:ℝ):=cast p (p.C-t^2) (p.A+t) p.β
theorem back_lim (h:Bank p):Tendsto (fun t=>code (backstep p t)) (𝓝[>] 0) (𝓝 (code p)):=by
  have hc:Continuous (fun t=>code (backstep p t)):=by unfold backstep cast E code base;fun_prop
  have ht:=hc.tendsto' 0 (code p) (by simp [backstep,align h.toRest])
  exact ht.mono_left nhdsWithin_le_nhds
theorem other (h:Bank p) (hg:grade p=0) (he:p.θ=0) (hp:5<Focused.strength p) (hv:At v (code p))
    (hc:Hopf.Clean (model p) (vertex p)) (hn:Nurse f p):∃v p,Sap v p∧p.θ<0∧Nurse f p:=by
  have ht:Continuous (fun t:ℝ=>p.q*p.β-t*p.k*(1+p.A+t)^2):=by fun_prop
  have ht:∀ᶠ t in 𝓝[>] (0:ℝ),0<p.q*p.β-t*p.k*(1+p.A+t)^2:=
    (ht.continuousAt.eventually_const_lt (by simpa using mul_pos h.left h.away)).filter_mono nhdsWithin_le_nhds
  have hh:∀ᶠ t in 𝓝[>] (0:ℝ),let r:=backstep p t;Sap (matchAt v (code r)) r∧r.θ<0∧Nurse f r:=by
    filter_upwards [ht,(back_lim h).eventually (sprout h hg hp hv hc),
      ((tag_ct (z:=code p) h.toRest.toSun).tendsto.comp (back_lim h)).eventually (Ash.holds.next hn (seed h.toRest hg hp hc)),
      self_mem_nhdsWithin] with t ht hs hu hn
    change 0<t at hn
    have hh:(backstep p t).θ<0:=by rw [backstep,cast_θ,he];linarith only [sq_pos_of_pos hn]
    have hj:0<grade (backstep p t):=by
      rw [h.grade,score,he] at hg
      rw [backstep,cast_grade,he]
      linarith only [hg,mul_pos hn ht]
    have hk:=hs rfl (.inl hh) hj
    exact ⟨hk,hh,hu (bloom hk).1⟩
  obtain ⟨t,ht⟩:=hh.exists
  exact ⟨_,_,ht⟩
end March
end Chambers.Skies.Median.Haven.Ash