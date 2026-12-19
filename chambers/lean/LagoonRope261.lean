import LagoonTank261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Tank
structure Rope (X:Tank) (b:Bool) (c:Sec):Prop where
  q:X.sheet.q=c.q
  s:0≤(X.r b-X.i b)*X.sheet.σ 0
  d:0≤X.d
  u:0≤X.sheet.u
  low:X.sheet.u≤1
  high:1≤X.sheet.v
  w:X.sheet.v≤X.w
  rad:X.z*X.sheet.ω=1-X.r b
  idx:X.r b*X.L c= -(1-X.r b)*(1+X.z^2)
  rate:X.d*X.r b=X.z*((1+2*c.q)*X.r b+X.sheet.B)
  axis:c.q*X.z^2*(X.i b-1)*(X.w-1)=1-X.r b
  A:X.r b*X.A c=(1+c.q*(X.w-1)*X.z^2)*(1+c.q*(X.i b-1)*X.z^2)
  upper:c.q*(X.w-1)*X.z^2≤max 1 (X.r b)
  index:X.d+c.κ*X.z=c.I*Real.sqrt (1+X.z^2)
variable {X Y:Tank} {c:Sec} {b:Bool}
theorem Sail.rope (h:X.Sail b c):X.Rope b c where
  q:=h.q
  s:=((X.signs b).mp h.site).2.2.le
  d:=h.d0
  u:=h.site.pos.1.le
  low:=h.site.pos.2.1.le
  high:=h.site.pos.2.2.le
  w:=h.site.good.sorted.2.1.le
  rad:=h.z ▸ h.live.radii
  idx:=by
    have he:(X.arm b).m*(X.r b)=1-X.r b:=h.live.scale
    rw [←h.toLock.L h.lead.ne',Sec.idx,h.z]
    linear_combination -(1+X.z^2)*he
  rate:=by
    rw [←h.z,←h.d,←h.q]
    exact div_mul_cancel₀ _ h.site.rates.1.ne'
  axis:=by rw [←h.q,←h.z];exact h.site.axis
  A:=by rw [←h.toLock.A h.lead.ne',←h.q,←h.z];exact h.site.ratioA
  upper:=by rw [←h.q,←h.z];exact h.site.bracket
  index:=by
    rw [←h.fiber.2.2,←h.fiber.2.1,←h.z,←h.d,Sec.I,div_mul_cancel₀ _ (by positivity)]
theorem persist_le {v u:Tank→ℝ} (hv:Continuous v) (hu:Continuous u)
    (hh:∃ᶠ Y in 𝓝 X,v Y≤u Y):v X≤u X:=by
  exact (isClosed_le hv hu).closure_subset (mem_closure_iff_frequently.mpr hh)
theorem persist_eq {v u:Tank→ℝ} (hv:Continuous v) (hu:Continuous u)
    (hh:∃ᶠ Y in 𝓝 X,v Y=u Y):v X=u X:=by
  exact (isClosed_eq hv hu).closure_subset (mem_closure_iff_frequently.mpr hh)
theorem Rope.limit (hh:∃ᶠ Y in 𝓝 X,Y.Rope b c):X.Rope b c where
  q:=persist_eq (v:=fun X=>X.sheet.q) (u:=fun X=>c.q) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.q)
  s:=persist_le (v:=fun X=>0) (u:=fun X=>(X.r b-X.i b)*X.sheet.σ 0) (by fun_prop) (by unfold Sheet.σ;fun_prop) (hh.mono fun _ h=>h.s)
  d:=persist_le (v:=fun X=>0) (u:=fun X=>X.d) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.d)
  u:=persist_le (v:=fun X=>0) (u:=fun X=>X.sheet.u) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.u)
  low:=persist_le (v:=fun X=>X.sheet.u) (u:=fun X=>1) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.low)
  high:=persist_le (v:=fun X=>1) (u:=fun X=>X.sheet.v) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.high)
  w:=persist_le (v:=fun X=>X.sheet.v) (u:=fun X=>X.w) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.w)
  rad:=persist_eq (v:=fun X=>X.z*X.sheet.ω) (u:=fun X=>1-X.r b) (by unfold Sheet.ω;fun_prop) (by fun_prop) (hh.mono fun _ h=>h.rad)
  idx:=persist_eq (v:=fun X=>X.r b*X.L c) (u:=fun X=> -(1-X.r b)*(1+X.z^2)) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.idx)
  rate:=persist_eq (v:=fun X=>X.d*X.r b) (u:=fun X=>X.z*((1+2*c.q)*X.r b+X.sheet.B)) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.rate)
  axis:=persist_eq (v:=fun X=>c.q*X.z^2*(X.i b-1)*(X.w-1)) (u:=fun X=>1-X.r b) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.axis)
  A:=persist_eq (v:=fun X=>X.r b*X.A c) (u:=fun X=>(1+c.q*(X.w-1)*X.z^2)*(1+c.q*(X.i b-1)*X.z^2)) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.A)
  upper:=persist_le (v:=fun X=>c.q*(X.w-1)*X.z^2) (u:=fun X=>max 1 (X.r b)) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.upper)
  index:=persist_eq (v:=fun X=>X.d+c.κ*X.z) (u:=fun X=>c.I*Real.sqrt (1+X.z^2)) (by fun_prop) (by fun_prop) (hh.mono fun _ h=>h.index)
end Lagoon.Tank
end Chambers.Sct.Inlet
