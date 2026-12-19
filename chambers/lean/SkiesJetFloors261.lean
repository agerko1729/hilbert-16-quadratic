import SkiesJetHeight261
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
variable {p M d D:ℝ} {x:Patch}
def cap (p d D:ℝ):=Table.bound p d D*height p d D
def energy (p M:ℝ):=M^(2*p)*M*(M+M)
def floorB (p d D:ℝ):=d/energy p (Patch.cap p d D)
def floorV (p d D:ℝ):=1/Table.bound p d D
theorem Range.bounds (h:Range p d D x) (hd:0<d) : 0<Patch.cap p d D ∧ x.1≤Patch.cap p d D ∧
    x.2.2≤Patch.cap p d D ∧ floorV p d D≤x.2.2:=by
  let P:=h.toTerrain.toBase.table
  have hr:=h.sides hd
  have ht:=mul_le_mul_of_nonneg_left (h.hcap hd) hr.hp.le
  have ha:=hr.outside.trans ht
  refine ⟨P.Ap.trans_le ha,ha,hr.vv.trans ht,(div_le_iff₀ hr.hp).mpr ?_⟩
  rw [mul_comm];exact P.hbig.le.trans hr.below
theorem Base.depth_cap (h:Base p x) (ha:x.1≤M) (hv:x.2.2≤M):
    depth p x≤energy p M*(x.2.1-1):=by
  let P:=h.table
  have hm:0<M:=P.Ap.trans_le ha
  have hb:x.2.1≤M:=h.outer.le.trans ha
  have hh:lam p x≤1/P.b:=by
    apply le_trans (Table.lambound h.wobbles.2)
    exact one_div_le_one_div_of_le P.bpos (by linarith only [mul_le_mul_of_nonneg_left P.ico.le P.bpos.le])
  obtain ⟨y,hy,hy'⟩:=(fixed (x:=x) h.power).value zero_lt_one h.gap
  have yp:=zero_lt_one.trans hy.1
  have yM:=hy.2.le.trans hb
  have wt:y^(2*p)/y≤M^(2*p):=(div_le_self (Real.rpow_nonneg yp.le _) hy.1.le).trans
    (Real.rpow_le_rpow yp.le yM (by linarith only [h.power]))
  have yl:0≤x.1-y:=sub_nonneg.mpr (hy.2.trans h.outer).le
  have yz:0≤x.2.1-y:=sub_nonneg.mpr hy.2.le
  have yt:0≤y+x.2.2:=(add_pos yp h.side).le
  have hi:(y-1)*(x.2.1-y)≤P.b^2:=by
    change _≤(x.2.1-1)^2
    rw [pow_two]
    exact mul_le_mul (sub_le_sub_right hy.2.le _) (sub_le_sub_left hy.1.le _) yz P.bpos.le
  have hj:(x.1-y)*(y+x.2.2)≤M*(M+M):=mul_le_mul (by linarith only [ha,yp]) (add_le_add yM hv) yt hm.le
  have hk:potential p x y≤energy p M*P.b^2:=by
    unfold potential energy;rw [expansion]
    have he:=mul_le_mul hi hj (mul_nonneg yl yt) (sq_nonneg _)
    have hu:=mul_le_mul wt he (mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.1.le) yz) (mul_nonneg yl yt))
      (Real.rpow_nonneg hm.le _)
    linarith only [hu]
  have hv:0≤high p x-low p x:= (pos_of_mul_pos_right h.depth_pos (sq_nonneg _)).le
  have hq:high p x-low p x≤energy p M*P.b^3:=by
    change potential p x y*P.b=high p x-low p x at hy'
    linarith only [hy',mul_le_mul_of_nonneg_right hk P.bpos.le]
  have hs:=mul_le_mul (pow_le_pow_left₀ h.lam_pos.le hh 2) hq hv (sq_nonneg _)
  calc
    _≤(1/P.b)^2*(energy p M*P.b^3):=hs
    _=energy p M*P.b:=by field_simp [P.bpos.ne']
    _=_:=rfl
theorem Range.floors (h:Range p d D x) (hd:0<d):
    0<floorV p d D ∧ 0<floorB p d D ∧ 1+floorB p d D≤x.2.1:=by
  obtain ⟨hm,ha,hv,_⟩:=h.bounds hd
  have hs:0<energy p (Patch.cap p d D):=by unfold energy;positivity
  have he:=h.depth.trans (h.toTerrain.toBase.depth_cap ha hv)
  refine ⟨one_div_pos.mpr (h.sides hd).hp,div_pos hd hs,?_⟩
  have ht:floorB p d D≤x.2.1-1:=(div_le_iff₀ hs).mpr (by linarith only [he])
  linarith only [ht]
end Chambers.Skies.Median.Jet.Patch