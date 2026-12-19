import RockTest261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
variable {f:Coeff} {l u r:ℝ}
def pos (p:DoubleParams):=rawOf p.chart
def neg (p:Params):Raw:=⟨p.q,1,p.C,1-p.A,p.e,p.j,p.A/(1+2*p.q)⟩
theorem mp (p:DoubleParams):(pos p).make=model p:=rfl
theorem mn (p:Params):(neg p).make=Bautin.model p:=rfl
theorem castp {p:DoubleParams} (hp:p.SmallRegion) (hm:0<m.2):Roof (pos p) m:=by
  have hb:0<1+2*p.q:=by linarith only [hp.hq]
  have ha: (chart (pos p)).score=p.L*(1+2*p.q)^2:=by
    unfold DoubleParams.L
    change (1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*(-1)^2=_
    have ht:1+p.q*2≠0:=by linarith only [hb]
    field_simp
  exact ⟨hp.hq,hp.hQ,ha.symm ▸ (mul_pos hp.hL (sq_pos_of_pos hb)).le,
    div_pos (zero_lt_one.trans hp.hp.1) hb,hm,fun h=>(by change (0:ℝ)< -1 at h;linarith)⟩
theorem castn {p:Params} (hp:LeastSide p) (hm:0<m.2) (ht:0<p.field.trace m):Roof (neg p) m:=by
  have hb:0<1+2*p.q:=by linarith only [hp.left]
  have hg:0<1-p.q:=by linarith only [hp.right]
  have ha: (chart (neg p)).score=p.θ*((1-p.q)*(1+2*p.q)^2):=by
    unfold Params.θ Params.k
    change (1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*1^2=_
    have ht:1+p.q*2≠0:=by linarith only [hb]
    field_simp
  exact ⟨hp.left,hp.right,ha.symm ▸ (mul_pos hp.theta (mul_pos hg (sq_pos_of_pos hb))).le,div_pos hp.pos hb,
    hm,fun _=>by rwa [mn,←field_trace,model_field]⟩
theorem bendp {p:DoubleParams} (hp:p.SmallRegion) (hm:0<m.2) (he:p.field.eval m=0):Curved p.field m:=by
  intro x hx hd
  have hh:p.field.FirstHit (markRay m) (launch m x) (launch m x):=by simpa only [sub_eq_zero.mp hx.2] using hx.1.hit
  rw [D,delta_eq hx.1 he,sub_eq_zero] at hd
  rw [D,delta_second hx.1 he]
  exact (ChamberNegative.both_neutral hp he hm hx.1.pos hh hd).elim (fun h=>h.2.ne) (fun h=>h.2.ne')
theorem bendn {p:Params} (hp:LeastSide p) (hm:0<m.2) (ht:0<p.field.trace m) (hg:m∈p.field.good):Curved p.field m:=by
  intro x hx hd
  have hh:p.field.FirstHit (markRay m) (launch m x) (launch m x):=by simpa only [sub_eq_zero.mp hx.2] using hx.1.hit
  have ha:p.α≤0:=by
    have hn:m∈p.field.marks:=by
      apply encard_ne_zero.mp
      exact ne_of_gt ((encard_pos.mpr ⟨_,hx⟩).trans_le (hit_count hg (horiz p) ht.ne'))
    rcases Params.sign_of_upper_mark hp.hp hm hn with h|h|h
    · exact (ht.not_ge h.1.le).elim
    · exact (ht.ne' h.1).elim
    exact h.2.le
  rw [D,delta_eq hx.1 hg.1,sub_eq_zero] at hd
  rw [D,delta_second hx.1 hg.1]
  exact (ChamberNegative.neutral_nonsink hp.pos hp.left hp.right hp.theta ha hg.1 hm hx.1.pos hh hd).ne'
end Chambers.Rock