import HoldFrame261
import HoldInterval261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel Cut
variable {P G:Base}
def pulseGood (P G:Base):=∃ V:Plane→Plane,vertical P (V (1,0)) ∧
  ContDiffAt ℝ 1 V (1,0) ∧ ∀x∈sky P,checked P G V x
theorem Air.pressure (h:Air P) (he:pulseGood P G):
    ∀ᶠ w:Base×Base×ℝ in 𝓝 (P,G,0),0<w.2.2 → Rich.pool w.1 → ¬FreeWall w.1 →
      crossing (w.1+w.2.2 • w.2.1) :=by
  obtain ⟨V,hv,hi,hj⟩:=he
  let T:=insert ((1,0):Plane) (sky P)
  have hT:IsCompact T:=(sky_compact h.high).insert _
  have hn:0∉T:=fun h₀=>by
    rcases h₀ with hp|hp
    · simpa using congrArg Prod.fst hp
    exact sky_clear h.merit hp
  have hd:∀x∈T,ContDiffAt ℝ 1 V x:=by
    rintro x (rfl|hx)
    · exact hi
    exact (hj _ hx).1
  obtain ⟨U,S,hu,hU⟩:=Cover.localize hT hn hd
  have hr:∀x∈sky P,checked P G U x:=by
    intro x hx
    have hv:=hU x (mem_insert_of_mem _ hx)
    obtain ⟨h₁,h₂⟩:=hj x hx
    refine ⟨h₁.congr_of_eventuallyEq hv,?_⟩
    rw [stage_reaction,hv.self_of_nhds,hv.fderiv_eq,←stage_reaction];exact h₂
  have ha:=uniform_pair hu h ((hU (1,0) (mem_insert ..)).self_of_nhds.symm ▸ hv) hr
  have ht:Tendsto (fun w:Base×Base×ℝ=>(w.1,w.2,(0:ℝ))) (𝓝 (P,G,0)) (𝓝 (P,stage G)):=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto _
  filter_upwards [ht.eventually ha] with w hw hp hq hb
  obtain ⟨r,hr⟩:=hq
  have hx:∃ K,Guard w.1.W K := by
    by_contra! hh
    exact hb ⟨hr.clean hh,hr.merit⟩
  obtain ⟨K,hg⟩:=hx
  obtain ⟨hh,hl⟩:=hw hp hr.localRim K hg
  have he:fnew w.1 (w.2,0)=(w.1+w.2.2 • w.2.1).W:=by ext i;fin_cases i <;>simp [fnew,fresh,bias]
  change Armored w.1 _ (fnew w.1 (w.2,0)) _ _ at hh
  rw [he] at hh
  exact armored_crossing hh hg hr.localRim hp hl
end Chambers.Sct.Hold
namespace Chambers.Sct.Hold.Wall
abbrev Vec:=ℝ×ℝ×ℝ
def raw (p:Params):Vec:=(p.m,p.r,p.s)
def drift (A:SetPoint) (v:Vec) (t:ℝ):Base:=
  let m:=Rich.m A.1 A.2
  let w:=(2*m+t*v.1)*v.1
  let u:=v.2.1*m+(A.2+t*v.2.1)*v.1
  let d:=2*v.1+v.2.1
  (((v.2.2-u,v.2.2+u+w),(d-v.2.1*Rich.u A.1 A.2-(A.2+t*v.2.1)*w,d)),0)
def send (A:SetPoint) (v:Vec) (t:ℝ):SetPoint:=(A.1+t • drift A v t,A.2+t*v.2.1)
variable (A:SetPoint) (v:Vec) (t:ℝ)
theorem cdrift:Continuous (fun Y:SetPoint×Vec×ℝ=>drift Y.1 Y.2.1 Y.2.2):=by
  unfold drift Rich.m Rich.u Rich.w Base.a Base.b Base.d;fun_prop
theorem csend:Continuous (fun Y:SetPoint×Vec×ℝ=>send Y.1 Y.2.1 Y.2.2):=by
  unfold send;have:=cdrift;fun_prop
theorem send_zero:send A v 0=A:=by simp [send]
theorem laws:(send A v t).1.cubic (send A v t).2=A.1.cubic A.2 ∧
    Rich.surplus (send A v t).1 (send A v t).2=Rich.surplus A.1 A.2:=by
  simp [send,drift,Base.cubic,Rich.surplus,Rich.m,Rich.u,Rich.w,Base.a,Base.b,Base.d,Base.h]
  constructor <;>ring
theorem grow (m r s z:ℝ):send (form m r s z,r) v t=
    (form (m+t*v.1) (r+t*v.2.1) (s+t*v.2.2) z,r+t*v.2.1):=by
  ext <;>simp [send,drift,form,Rich.m,Rich.u,Rich.w,Base.a,Base.b,Base.d] <;>ring
theorem goal {p q:Params} {z:ℝ} (ht:t≠0):send (p.point z) (t⁻¹ • (raw q-raw p)) t=q.point z:=by
  unfold Params.point Params.base;rw [grow]
  simp [raw,ht]
end Chambers.Sct.Hold.Wall