import LagoonKeel261
import LagoonUniform261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
namespace Tank
variable (X:Tank) (b:Bool)
def map:=Keel.of (X.arm b)
def Sailor:=X.Sail b (X.arm b)
variable {X b}
theorem Sail.auto {c:Sec} (h:X.Sail b c):X.Sailor b:=⟨⟨Sec.self _,h.z,h.d⟩,h.site,h.d0⟩
theorem Sail.map_live {c:Sec} (h:X.Sail b c):(X.map b).Sound ∧ (X.map b).decode b=X:=by
  obtain ⟨ht,hi,hw⟩:=h.live.sounds h.site.roots h.site.good.1.1.ne' h.site.rates.2.2.2.1
  refine ⟨ht,?_⟩
  unfold map Keel.decode
  rw [hi,hw,h.live.from_q,h.live.from_r,show (Keel.of (X.arm b)).z=X.z from h.z,show (Keel.of (X.arm b)).d=X.d from h.d]
  cases b<;>rfl
end Tank
namespace Keel
variable {X:Keel} {b:Bool}
def Valid (X:Keel) (b:Bool):=X.Sound ∧ (X.decode b).chosen b ∧ 0<X.d
theorem Valid.near (h:X.Valid b):∀ᶠ Y in 𝓝 X,Y.Valid b:=
  h.1.near.and ((((h.1.cont b).tendsto).eventually h.2.1.near).and (cd.continuousAt.eventually_const_lt h.2.2))
theorem Valid.back (h:X.Valid b):(X.decode b).map b=X:=by
  let a:=(X.decode b).sheet
  let e:=(X.decode b).arm b
  have hu:=h.1
  have hv:=h.2.1
  have hl:e.Live:=hv.live
  have hq:e.q=X.Q:=rfl
  have ha:a.q=X.Q:=rfl
  have hr:e.r=X.r:=(X.unpack b).1
  have hw:(X.decode b).sheet.w=X.w:=rfl
  have hk:X.r≠0:=hr ▸ hl.1.ne'
  have hm:1-X.r≠0:=hr ▸ sub_ne_zero.mpr hl.2.1.symm
  have hj:e.ω^2=X.omega^2:=by
    change (X.decode b).sheet.ω^2=_
    rw [hv.good.sqω,hv.root_prod,(X.unpack b).1,(X.unpack b).2,hw,mul_assoc,X.times hu.gap.le]
    change X.Q*(1-X.r)*X.J=_
    unfold J omega;field_simp [hu.z,hu.q]
  have ho:e.ω=X.omega:=by nlinarith only [hj,hl.2.2,hu.omega]
  have hz:e.α=X.z:=by rw [Sec.α,hr,ho,omega];field_simp [hu.z]
  have hd:e.d=X.d:=by
    have hh:e.d*((X.decode b).r b)=e.α*((1+X.Q)*(1+(X.decode b).r b)-X.Q*((X.decode b).i b+X.w)):=hv.saddle_rate
    rw [(X.unpack b).1,(X.unpack b).2,X.plus,hz,S,mul_div_cancel₀ _ hu.q] at hh
    apply mul_right_cancel₀ hk
    field_simp [hu.z] at hh;linarith only [hh]
  have hi:e.idx=X.L:=by
    rw [Sec.idx,Sec.m,hr,hz,r]
    field_simp [hu.denom];ring
  have hb:e.B=X.B:=by rw [Sec.B,hz,hd,hq,hi,Q,div_mul_cancel₀ _ hu.idx];ring
  have he:e.A=X.A:=by rw [Sec.A,hz,hd,hi,L];ring
  have hh:e.κ=X.κ:=by change e.A+2*e.B-1=_;rw [he,hb,A];ring
  exact Prod.ext (Prod.ext hh hd) (Prod.ext hz hb)
theorem Valid.sail (h:X.Valid b):(X.decode b).Sailor b:=
  ⟨⟨Sec.self _,congrArg z h.back,congrArg d h.back⟩,h.2.1,h.2.2.le⟩
theorem Valid.base_eq (h:X.Valid b):((X.decode b).arm b).model=X.base:=
  (fromBase _).symm.trans (congrArg base h.back)
theorem Valid.air (h:X.Valid b) (hn:X.base.first<0):Hold.Air X.base:=by
  rw [←h.base_eq] at *
  exact ⟨h.2.1.live.high h.2.1.good.1.1.ne' h.2.1.harbor,hn,h.2.1.index,h.2.2.trans_eq (congrArg d h.back).symm,h.2.1.screen.apart⟩
def dark (X:Keel) (b:Bool) (f:Coeff):=X.Valid b ∧ X.base.first<0 ∧ (X.decode b).sheet.ashore ∧ (X.decode b).sheet.bears f
theorem dark.guard (h:X.dark b f) (ho:(field f).cycles.encard=1):∃K,Guard X.base.W K:=by
  by_contra! he
  have hr:=h.1.2.1
  apply h.2.2.2.dark ho
  apply hr.free.mp
  have hn:=h.2.1
  rw [←h.1.base_eq] at he hn
  exact ⟨hr.harbor.clean (SecWeak.origin ..).2.1 he,hn⟩
@[fun_prop] theorem cfirst:Continuous (fun X:Keel=>X.base.first):=by unfold Base.first SecWeak.ell Base.a Base.b Base.d Base.h;fun_prop
end Keel
namespace Tank
variable {X:Tank} {b:Bool} {c:Sec}
theorem Sail.vmap (h:X.Sail b c) (hd:0<X.d):(X.map b).Valid b:=
  ⟨h.map_live.1,h.map_live.2.symm ▸ h.site,hd.trans_eq h.d.symm⟩
theorem Sail.dark (h:X.Sail b c) (hd:0<X.d) (hn:X.sheet.sign<0)
    (he:X.sheet.ashore) (hf:X.sheet.bears f):(X.map b).dark b f:=by
  have hv:=h.vmap hd
  refine ⟨hv,?_⟩
  rw [←hv.base_eq,h.map_live.2];exact ⟨h.site.sign.mpr hn,he,hf⟩
end Tank
end Lagoon
end Chambers.Sct.Inlet
