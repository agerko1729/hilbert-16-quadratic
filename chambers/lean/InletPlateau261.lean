import InletRoot261

/-! The upper region is still regular at a passive double root. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
def Plateau (a:Sheet):=a.q∈Ioo 0 1 ∧ a.u≤a.v ∧ a.Split
theorem Valid.plateau (h:a.Valid) (hs:a.Split):a.Plateau:=⟨h.1,h.2.1.le,hs⟩
namespace Plateau
variable (h:a.Plateau)
include h
theorem un:a.u<0:=h.2.1.trans_lt h.2.2.1
theorem wp:0<a.w:=h.2.2.2.1
theorem wn:a.w<1:=h.2.2.2.2
theorem pos:0<a.Δ:=mul_pos (mul_pos (mul_pos h.1.1 (by linarith only [h.un])) (by linarith only [h.2.2.1])) (sub_pos.mpr h.wn)
theorem cp:0<a.C:=mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.1.1 h.un) h.2.2.1) h.wp
theorem bp:0<a.B:=by
  unfold B
  linarith only [mul_pos h.1.1 (show 0<1-a.u-a.v-a.w by linarith only [h.un,h.2.2.1,h.wn])]
theorem range (t:ℝ):Sct.Face (a.F t):=by
  apply horizontal (a.mark t).1 rfl one_pos h.1.1 h.1.2 one_pos h.cp
  · simpa [F] using h.cp
  simp [F]

theorem root (he:vel (a.F t) p=0):1-p.1∈a.poles:=by
  obtain ⟨hn,hr⟩:=a.read he
  have hh:=a.at_point t hn
  rw [hr,he] at hh
  have hc:a.q*a.prod (1-p.1)/(1-p.1)^2=0:=congrArg Prod.fst hh.symm
  exact (a.prod_eq _).mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hc).resolve_right (pow_ne_zero _ hn))).resolve_left h.1.1.ne')

theorem few (t:ℝ):(zeros (a.F t)).Finite:=by
  have hp:a.poles.Finite:=by simp [poles]
  apply (hp.image point).subset
  intro p he; exact ⟨_,h.root he,(a.read he).2⟩
theorem top (he:vel (a.F t) p=0) (hp:Lift.up p∈Upper):p=0 ∨ p=point a.w:=by
  have hr:=h.root he
  obtain ⟨hn,hu⟩:=a.read he
  have hv:=a.transverse t p
  rw [he,Prod.snd_zero] at hv
  have hw:0<1-p.1:=pos_of_mul_pos_left (by linarith only [hv]) ((upper_up p).mp hp)
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with hl|hl|hl|hl
  · left;rw [hl] at hu;rw [←hu];ext <;>simp [point]
  · exact (h.un.not_gt (hw.trans_eq hl)).elim
  · exact (h.2.2.1.not_gt (hw.trans_eq hl)).elim
  exact .inr (hu.symm.trans (congrArg point hl))
theorem saddle (t:ℝ):det (a.F t) (point a.w)<0:=by
  apply neg_of_mul_neg_left _ h.wp.le
  rw [a.det_at (by simp [poles]) h.wp.ne' t]
  simp only [slope,sub_self,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg h.1.1 (mul_neg_of_neg_of_pos (sub_neg.mpr h.wn)
    (mul_pos (sub_pos.mpr (h.un.trans h.wp)) (sub_pos.mpr (h.2.2.1.trans h.wp))))
theorem simple (he:vel (a.F t) p=0) (hp:Lift.up p∈Upper):det (a.F t) p≠0:=by
  rcases h.top he hp with rfl|rfl
  · exact (a.mark t).2.2.trans_ne h.pos.ne'
  exact (h.saddle t).ne
theorem rate (ht:0≤t):0<tr (a.F t) (point a.w):=by
  apply pos_of_mul_pos_left _ h.wp.le
  rw [a.tr_point t h.wp.ne']
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h.wn) (add_pos
    (mul_pos (show 0<1+2*a.q by linarith only [h.1.1]) h.wp) h.bp)) ht
theorem expands (ht:0≤t):Limit.AffineLocal.Expands (a.F t) Upper:=by
  refine ⟨by rw [(h.range t).sector.infty.2.2];norm_num,?_⟩
  intro z hm hz hw
  have he:=finite_zero hw.ne' hz.2.1
  have hd:=(hz.2.2.resolve_right (fun hh=>hw.ne' hh.1)).2
  have hv:radial (a.F t) z=0:=by
    have hx:=congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero]
  have hh:Lift.up (affine z)∈Upper:=by rwa [Lift.up_affine hz.1 hw]
  rcases h.top he.2 hh with hk|hk
  · rw [hk,(a.mark _).2.2] at hd
    exact (h.pos.not_gt hd).elim
  rw [hk];exact mul_pos hw (h.rate ht)
open Limit
omit h in
private theorem regular (hi:¬badInfinity f) (hf:(fixed f).Finite)
    (hs:∀p,vel f p=0 → Lift.up p∈Upper → det f p≠0):LocalUpper f Upper:=by
  refine ⟨hf,?_⟩
  intro p hp hS hn
  rcases hp.1.2.eq_or_lt with he|hw
  · have hh : p = (p.1,0) := Prod.ext rfl he.symm
    rw [hh] at hp ⊢
    exact Local.equator hi hp
  have he:Lift.up (affine p)∈Upper:=by rwa [Lift.up_affine hp.1 hw]
  exact Local.interior_of_hyp hp (hs _ (finite_zero hw.ne' hp.2).2 he) (fun h e=>hn ⟨hp,hw,h,e⟩) hw
theorem upper (t:ℝ):LocalUpper (a.F t) Upper:=by
  have hi:=(h.range t).sector.infty.1
  exact regular hi (cardinal_fixed (h.few t) hi) (fun _=>h.simple)
theorem neg_upper (t:ℝ):LocalUpper (-(a.F t)) Upper:=by
  have hi:=Node.neg_infinity (h.range t).sector.infty.1
  have hz:fixed (-(a.F t))⊆fixed (a.F t):=by
    intro p hp
    refine ⟨hp.1,?_⟩
    simpa [hp.2] using smul_compact (-1:ℝ) (-(a.F t)) p
  apply regular hi ((h.upper t).finite.subset hz)
  intro p he hp
  rw [←neg_one_smul ℝ (a.F t),smul_det]
  have he':vel (a.F t) p=0:=by simpa only [Node.neg_vel,neg_eq_zero] using he
  exact mul_ne_zero (by norm_num) (h.simple he' hp)
end Plateau
end Sheet
end Chambers.Sct.Inlet
