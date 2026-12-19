import SkiesAshMotion261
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

def E (p:Params) (c a b:ℝ):=(c+(1+p.q)*p.t^2)*(1-a)-b
def cast (p:Params) (c a b:ℝ):Params:={p with C:=c,A:=a,e:=E p c a b,j:=(1+p.q)*p.t^2-a*(c*a+E p c a b)}
variable {c b:ℝ}
theorem align (h:Rest p):cast p p.C p.A p.β=p:=by
  have he:E p p.C p.A p.β=p.e:=by unfold E;rw [p.interpolate_e h.pos h.bank.ne',h.pole];ring
  unfold cast;rw [he,show (1+p.q)*p.t^2-p.A*(p.C*p.A+p.e)=p.j from h.ceiling]
theorem measure (h:Sun (cast p c a b)):(cast p c a b).α=0 ∧ (cast p c a b).β=b:=by
  let r:=cast p c a b
  have hu:r.α=0:=by
    unfold Params.α
    rw [height_eq h.range,show height r (base r)=0 from sub_self _]
    simp
  refine ⟨hu,?_⟩
  have hg:=r.interpolate_e h.pos h.bank.ne'
  rw [hu,sub_zero] at hg
  exact sub_right_inj.mp hg.symm
theorem daytime (h:Sun p) (ha:0<a) (hc:c<0) (he:p.C-p.θ≤c):Sun (cast p c a b):=by
  refine ⟨ha,h.left,h.right,hc,?_⟩
  have ht:=h.bank
  have hk:=h.k_pos
  have hu:1+4*p.k*(p.C-p.θ)=p.t^2:=by
    unfold Params.θ Params.t;have hq:=h.left;field_simp;ring
  change 0<1+4*p.k*c
  linarith only [hu,mul_le_mul_of_nonneg_left he hk.le,sq_pos_of_pos (show 0<p.t from inv_pos.mpr ht)]
theorem rooted (h:Sun (cast p c a b)) (ha:1<a) (hb:0<b):Rest (cast p c a b):=by
  let r:=cast p c a b
  obtain ⟨hu,hv⟩:=measure h
  refine ⟨h,hu,hv.trans_gt hb,?_⟩
  have he:r.field.det (vertex r)=(r.t-2*r.C*r.A-r.e)*r.A-r.t^2:=by
    simp [FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex]
    linear_combination r.t*(id_t h.range)
  have hp:0<p.q:=h.left
  have hc:c<0:=h.down
  have ht:0<p.t:=inv_pos.mpr h.bank
  have hl:p.t<1:=by linarith only [show (1+2*p.q)*p.t=1 from mul_inv_cancel₀ h.bank.ne',mul_pos hp ht]
  rw [he]
  change 0<(p.t-2*c*a-E p c a b)*a-p.t^2
  have hi:p.t<p.t-2*c*a-E p c a b:=by
    unfold E
    linarith only [mul_pos (mul_pos (add_pos zero_lt_one hp) (sq_pos_of_pos ht)) (sub_pos.mpr ha),
      mul_neg_of_neg_of_pos hc (by linarith only [ha]:0<1+a),hb]
  linarith only [mul_lt_mul_of_pos_right hi (zero_lt_one.trans ha),mul_lt_mul_of_pos_left (hl.trans ha) ht]
def walk (p:Params) (a:ℝ):=cast p (C p a) a (B p a)
theorem back (h:Clear v p):walk p p.A=p:=by rw [walk,origin h.tree h.grade,first,align h.tree.toRest]
theorem walk_ct (h:Bank p) (ha:p.A≤a): ContinuousAt (fun x=>code (walk p x)) a:=by
  have hc:=(C_D h ha).continuousAt
  have hb:=(speed h ha).continuousAt
  unfold walk code base cast E;dsimp;fun_prop
theorem ignite (p:Params) (a:ℝ):(walk p a).θ=D p a:=by unfold walk cast C Params.θ Params.k;dsimp;ring
theorem tree (h:Clear v p) (ha:a∈Icc p.A (top p)):Bank (walk p a):=by
  have hs:=h.tree.pos.trans_le ha.1
  have hu:0≤D p a:=by
    rcases ha.2.eq_or_lt with rfl|hh
    · rw [finish h.tree]
    exact (angle h.tree hh hs).le
  have hg:Sun (walk p a):=by
    apply daytime h.tree.toRest.toSun hs
    · have hf:=(wanes h.tree h.power).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.1) ha.1
      rw [origin h.tree h.grade] at hf
      exact hf.trans_lt h.tree.down
    unfold C;linarith only [hu]
  exact ⟨rooted hg (h.tree.tall.trans_le ha.1) (gain h.tree a),room (p:=p) (a:=a) h.tree ha.1⟩
theorem flat (h:Clear v p) (ha:a∈Icc p.A (top p)):grade (walk p a)=0:=by
  have hu:=tree h ha
  have hk:=h.tree.k_pos
  have hb:=h.tree.pos.trans_le ha.1
  rw [hu.grade,score,ignite]
  change (p.q*a-p.k)*(cast p _ _ _).β+p.k*(1+a)^2*D p a=0
  rw [(measure hu.toRest.toSun).2];unfold D;field_simp;ring
theorem bright (h:Clear v p) (ha:a∈Ico p.A (top p)):Bright (walk p a):=
  ⟨(ignite p a).trans_gt (angle h.tree ha.2 (h.tree.pos.trans_le ha.1)),h.bright.2⟩
theorem high (h:Clear v p) (ha:p.A≤a):5<Focused.strength (walk p a):=sub_pos.mp (good (p:=p) (a:=a) h.tree h.power ha)
end March
end Chambers.Skies.Median.Haven.Ash