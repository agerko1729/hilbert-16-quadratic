import StrandWick261

/-! A barrier for strongly negative linear
    coefficients at fixed angular data. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
namespace Wing
variable {p:Params} {r N J H y:ℝ}
structure Scale (p:Params) (r N J H:ℝ):Prop where
  ok:Ready p.C p.q r N J H
  A:1<p.A
  high:p.A≤N
  e:p.e= -big p.C*H^2
  α:0≤p.α

def D (p:Params):=p.A/(1+2*p.q)/2
def wall (p:Params) (r H:ℝ) (w:Plane):=w.1-B r H (D p) w.2
def flow (p:Params) (r H:ℝ) (w:Plane):=
  (p.field.eval w).1-(r*K r H w.2-w.2+D p/w.2)/w.2*(p.field.eval w).2

theorem along {z:ℝ→Plane} {t:ℝ} (h:HasDerivAt z (p.field.eval (z t)) t)
    (hy:0<(z t).2) : HasDerivAt (wall p r H ∘ z) (flow p r H (z t)) t:=by
  have hx:HasDerivAt (fun s=>(z s).1) _ t:=h.fst
  have ht:HasDerivAt (fun s=>(z s).2) _ t:=h.snd
  have he:=(rate (H:=H) (r:=r) hy (D p)).comp (h:=fun s=>(z s).2) t ht
  exact hx.fun_sub he

namespace Scale
variable (h:Scale p r N J H)
include h
theorem band:1/4≤D p ∧ 2*D p≤N:=by
  have hq:=h.ok.right
  have hn:0<1+2*p.q:=by positivity
  have hl : 1/2≤p.A/(1+2*p.q):=(le_div_iff₀ hn).mpr (by linarith only [h.A,h.ok.between,h.ok.small])
  have hu : p.A/(1+2*p.q)≤p.A:=(div_le_iff₀ hn).mpr (by nlinarith only [h.A,hq])
  unfold D;constructor <;> linarith only [hl,hu,h.high]
theorem Dpos:0<D p:=lt_of_lt_of_le (by norm_num) h.band.1
theorem tpos:0<p.t:=by have hq:=h.ok.right;unfold Params.t;positivity
theorem budget:p.j ≤ big p.C*N*H^2+N:=by
  have hp:=h.A
  have hA:0<p.A:=by linarith
  have he:=h.α
  unfold Params.α at he
  rw [le_div_iff₀ (by positivity),zero_mul,neg_nonneg,p.R_expand hA.ne',h.e] at he
  have ht:=h.tpos
  have hC:=h.ok.pos
  have hq:=h.ok.right
  have hb : 0≤big p.C*H^2:=by unfold big;positivity
  have hd:p.A*p.t=2*D p:=by unfold D Params.t;ring
  have hg:0≤p.C*p.A^2+(p.A-1)*p.A*p.t/p.A+p.q*p.A^2*p.t^2/p.A^2:=by positivity
  linarith only [hd,he,hg,h.band.2,mul_le_mul_of_nonneg_left h.high hb]
theorem taller (hy:0<y) (hs:0<Confinement.slope p y):H^2<y:=by
  by_contra! he
  have hp:=h.A
  have ht:=h.tpos
  have hq:=h.ok.right
  have hb:0≤Confinement.c₁ p/y^2+2*Confinement.c₂ p/y^3:=by
    unfold Confinement.c₁ Confinement.c₂;positivity
  unfold Confinement.slope at hs
  rw [h.e,big] at hs
  linarith only [hs,hb,mul_le_mul_of_nonneg_left he h.ok.pos.le,
    mul_nonneg h.ok.pos.le (sq_nonneg H),sq_nonneg H]
theorem down {w:Plane} (hy:0<w.2) (hh:w.2≤H^2) (he:wall p r H w=0):flow p r H w<0:=by
  have hw:w.1=K r H w.2-w.2-D p/w.2:=sub_eq_zero.mp he
  have hc:(p.field.eval w).2/w.2=w.1+2*(D p/w.2):=by
    rw [p.field_eval,D]
    dsimp only
    field_simp
  have ht:w.2*(D p/w.2)≤N:=by rw [mul_div_cancel₀ _ hy.ne'];linarith only [h.band.2,h.Dpos]
  have hk:K r H w.2≤H^2/2:=(mono h.ok.hpos (h.ok.right.trans h.ok.between) hy hh).trans_eq (roof h.ok.hpos)
  unfold flow
  rw [div_mul_eq_mul_div,mul_div_assoc,hc,p.field_eval]
  dsimp only
  rw [hw]
  exact h.ok.normal h.A h.high h.e h.budget hy hh (Kpos h.ok.hpos hy) hk (div_pos h.Dpos hy) ht
    (h.ok.either _ hy _ h.band.1)
theorem bottom (hy:0<y) (hl:y<p.A):wall p r H (p.xNull y,y)<0:=by
  have he:p.xNull y= -2*(D p/y):=by
    have hq:=h.ok.right
    unfold Params.xNull D
    field_simp
  have hd:=div_pos h.Dpos hy
  have hk:=Kpos (r:=r) h.ok.hpos hy
  have hu:=le_mul_of_one_le_left h.ok.hpos.le h.ok.one
  unfold wall B
  dsimp only
  rw [he]
  rcases h.ok.either _ hy _ h.band.1 with ht|ht <;>
    linarith only [ht,hd,hk,hu,hl,h.high,h.ok.high]
theorem finish {w:Plane} (he:w.2=H^2) (hv:0<(p.field.eval w).2):0<wall p r H w:=by
  rw [p.field_eval,he] at hv
  have hx: -2*D p < w.1*H^2:=by unfold D;linarith only [hv]
  have hy:=sq_pos_of_pos h.ok.hpos
  have hd:2*D p<H^2*H^2:=by nlinarith only [h.band.2,h.ok.up,h.ok.lev]
  unfold wall B
  rw [he,roof h.ok.hpos]
  apply pos_of_mul_pos_left _ hy.le
  linarith only [hx,hd,div_mul_cancel₀ (D p) hy.ne']
end Scale
end Wing
end Chambers.Sct.Jump.Wire