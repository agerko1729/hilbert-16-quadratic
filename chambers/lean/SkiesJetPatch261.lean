import SkiesJetSignal261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine
abbrev Patch:=ℝ×Plane
def Table.point (P:Table):Patch:=(P.A,P.B,P.v)
def Table.drive (P:Table):Patch:=(P.da,P.db,P.dc)
namespace Patch
variable (p:ℝ) (x:Patch)
def h:=((1+p)*(x.1+x.2.1-x.2.2-1)-1)/(2*p+3)
def V:=(x.1-1)*(x.2.1-1)*(x.2.2+1)
def S:=(x.1-1)*(x.2.1-1)-(x.1-1+(x.2.1-1))*(x.2.2+1)
def U:=x.1*x.2.1*x.2.2
def L:= -(h p x-1)*(S x/V x+p)-1
def w:=Real.sqrt ((p+1)*V x)
def z:=(x.2.1-1)/x.2.1
def y:=(x.2.1-1)/w p x
def d:=y p x*(2*p+3)*(h p x-x.2.1)/x.2.1
def sec:=pres (p+1) (z x*(1+(y p x)^2)) (y p x) (d p x)
def map:=axis (x.2.1-1) (z x) (y p x) (w p x)
def model (C:ℝ):=cut (p+1) C (C*x.2.2) (C*(x.2.1-1)) (C*(x.1-1))
structure Base:Prop where
  power:0<p
  gap:1<x.2.1
  outer:x.2.1<x.1
  side:0<x.2.2
  time:x.2.1≤h p x
structure Terrain:Prop extends Base p x where
  opens:z x/(x.2.2+1)<1-(p+1)*z x
  active:x.2.1<h p x
  merit:L p x<0
variable {p x}
def Base.table (hx:Base p x):Table:=
  ⟨x.1,x.2.1,x.2.2,p,h p x,hx.gap,hx.outer,hx.side,hx.power,hx.time⟩
theorem Base.aligned (hx:Base p x):hx.table.Aligned:=by
  have hp:=hx.power
  unfold Table.Aligned Table.T Table.a Table.b Table.c Table.H table h
  dsimp only;field_simp;ring
theorem Base.wobbles (hx:Base p x):hx.table.Wobbles:=by
  refine ⟨hx.aligned,?_⟩
  have hh:=hx.table.he hx.aligned
  apply lt_of_mul_lt_mul_left _ hx.table.rpos.le
  rw [hh,hx.table.re]
  have hj:=mul_pos hx.table.kpos (show 0<hx.table.A-hx.table.B+hx.table.v+1 by
    linarith only [hx.table.lt,hx.table.side])
  linarith only [hj,hx.table.gt,hx.table.lt]
theorem Terrain.sector (hx:Terrain p x):Sct.Cut.Sectorial (sec p x):=
  hx.toBase.table.cutaway hx.toBase.aligned hx.opens
theorem Terrain.air (hx:Terrain p x):Sct.Hold.Jet.LocalAir (sec p x):=
  hx.toBase.table.air hx.toBase.aligned hx.opens hx.active hx.merit
theorem Base.smooth (hx:Base p x) : ContDiffAt ℝ 1 (sec p) x ∧ ContDiffAt ℝ 1 (map p) x ∧ ContDiffAt ℝ 1 (w p) x:=by
  have hv:(p+1)*V x≠0:=(mul_pos hx.table.kpos hx.table.Vpos).ne'
  have he:w p x≠0:=hx.table.wp.ne'
  have hp:x.2.1≠0:=hx.table.big.ne'
  have hr:2*p+3≠0:=hx.table.rpos.ne'
  have hi:ContDiffAt ℝ 1 (w p) x:=by
    exact (show ContDiffAt ℝ 1 (fun x:Patch=>(p+1)*V x) x from by unfold V;fun_prop).sqrt hv
  have hj:ContDiffAt ℝ 1 (y p) x:=(contDiffAt_snd.fst.sub contDiffAt_const).div hi he
  have hk:ContDiffAt ℝ 1 z x:=(contDiffAt_snd.fst.sub contDiffAt_const).div contDiffAt_snd.fst hp
  have hl:ContDiffAt ℝ 1 (d p) x:=by unfold d h;fun_prop (disch:=assumption)
  refine ⟨?_,?_,hi⟩
  · unfold sec pres;fun_prop
  unfold map axis;fun_prop
theorem Terrain.near (hx:Terrain p x):∀ᶠ y in 𝓝 x,Terrain p y:=by
  have hr:2*p+3≠0:=hx.toBase.table.rpos.ne'
  have hv:V x≠0:=hx.toBase.table.Vpos.ne'
  have hp:x.2.1≠0:=hx.toBase.table.big.ne'
  have hc:x.2.2+1≠0:=hx.toBase.table.cpos.ne'
  have ht:ContinuousAt (h p) x:=by unfold h;fun_prop
  have hl:ContinuousAt (L p) x:=by
    unfold L S
    have hs:Continuous V:=by unfold V;fun_prop
    fun_prop (disch:=assumption)
  have hz:ContinuousAt z x:=by unfold z;fun_prop (disch:=assumption)
  have hu:ContinuousAt (fun y=>z y/(y.2.2+1)) x:=hz.div (continuousAt_snd.snd.add continuousAt_const) hc
  have ha:ContinuousAt (fun y=>1-(p+1)*z y) x:=continuousAt_const.sub (continuousAt_const.mul hz)
  filter_upwards [continuousAt_snd.fst.eventually_const_lt hx.gap,
    continuousAt_snd.fst.eventually_lt continuousAt_fst hx.outer,
    continuousAt_snd.snd.eventually_const_lt hx.side,
    continuousAt_snd.fst.eventually_lt ht hx.active,hu.eventually_lt ha hx.opens,hl.eventually_lt_const hx.merit] with y h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨⟨hx.power,h₁,h₂,h₃,h₄.le⟩,h₅,h₄,h₆⟩
end Patch
end Chambers.Skies.Median.Jet