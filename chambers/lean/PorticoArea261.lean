import PorticoGap261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles (ReturnAt)
namespace Data
variable {u:Data} {T:ℝ} {z:ℝ→Plane} {G:Set Plane} {P:ℝ→ℝ}
def Open (u:Data):=leadingTag (model u)= -2
def Colour (u:Data):=Open u ∧ 0≤a u ∧ 0≤c u ∧ 0<score u
lemma Colour.ne (h:Colour u):b u≠0:=by
  intro he
  have ht:determinant (SaddleForm.matrix (model u) (0,1) 0)<0:=(SaddleForm.neg_iff _).mp h.1 _ (by simp)
  simp [SaddleForm.matrix,model,determinant,Affine.wedge,he] at ht
  linarith only [ht,mul_nonneg h.2.1 h.2.2.1]
def gain (u:Data) (p:Plane):=a u*p.1^2+c u*p.2^2
def height (u:Data) (p:Plane):=b u*(b u*p.1-1)
lemma Colour.positive (h:Colour u) (hg:Guard (model u) G):∃p∈G,0<gain u p:=by
  obtain ⟨r,hr,hm⟩:=hg.point (show (1,1)≠(0:Plane) by simp)
  have hp:=mul_pos h.2.2.2 (sq_pos_of_pos hr)
  refine ⟨_,hm.1,?_⟩
  simp [gain,score] at hp ⊢;linarith only [hp]
lemma alter (hz:(field (model u)).Solution z) (t:ℝ):HasDerivAt (height u ∘ z)
    (b u*(z t).2*height u (z t)+(b u)^2*gain u (z t)) t:=by
  have he:=hz t;rw [field_eval] at he
  have hh:HasDerivAt (fun t=>(z t).1) (vel (model u) (z t)).1 t:=he.fst
  apply (((hh.const_mul (b u)).sub_const 1).const_mul (b u)).congr_deriv
  simp [height,gain,model,vel,hom];ring
lemma Colour.exponent (h:Colour u) (hg:Guard (model u) G) (hz:(field (model u)).Solution z)
    (hT:0<T) (ht:Periodic z T) (he:range z=G):0<∫s in 0..T,(field (model u)).trace (z s):=by
  let A:=fun t=>b u*(z t).2
  let W:=fun t=>Barrier.scale A t*height u (z t)
  let Q:=fun t=>Barrier.scale A t*((b u)^2*gain u (z t))
  have hc:Continuous z:=continuous_iff_continuousAt.mpr fun t=>(hz t).continuousAt
  have ha:Continuous A:=continuous_const.mul hc.snd
  have hW (t):HasDerivAt W (Q t) t:=Barrier.weighted_rate ha (alter hz t)
  have hQ (t):0≤Q t:=mul_nonneg (Barrier.scale_pos _ _).le (mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg h.2.1 (sq_nonneg _)) (mul_nonneg h.2.2.1 (sq_nonneg _))))
  have hm:Monotone W:=monotone_of_deriv_nonneg (fun t=>(hW t).differentiableAt) (fun t=>(hW t).deriv.symm ▸ hQ t)
  have hb:W 0<W T:=by
    obtain ⟨p,hp,hg'⟩:=h.positive hg
    obtain ⟨t,rfl⟩:=he.symm.subset hp
    obtain ⟨s,hs,hh⟩:=ht.exists_mem_Ico hT t 0
    rw [zero_add] at hs
    have hk:0<Q s:=mul_pos (Barrier.scale_pos _ _) (mul_pos (sq_pos_of_ne_zero h.ne) (hh ▸ hg'))
    have hu:0<deriv (fun x=>W x-W s) s:=by rw [((hW s).sub_const (W s)).deriv];exact hk
    obtain ⟨v,hv,hv'⟩:=((rising_sign hu (sub_self _)).1.and (Ioo_mem_nhdsGT hs.2)).exists
    exact ((hm hs.1).trans_lt (sub_pos.mp hv)).trans_le (hm hv'.2.le)
  obtain ⟨r,_,hr⟩:=hg.point (show (0,1)≠(0:Plane) by simp)
  obtain ⟨t,he'⟩:=he.symm.subset hr.1
  obtain ⟨s,hs,hh⟩:=ht.exists_mem_Ico hT t 0
  rw [zero_add] at hs
  have hp:height u (z s)= -b u:=by rw [←hh,he'];simp [height]
  have hw:W s=Barrier.scale A s*(-b u):=by unfold W;rw [hp]
  have he:z T=z 0:=by simpa using ht 0
  have hv:W T=Real.exp (-(b u*(∫s in 0..T,(field (model u)).trace (z s))))*W 0:=by
    simp only [W,Barrier.scale,A,he,intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_mul,field_trace,trace]
    rw [intervalIntegral.integral_const_mul]
  by_contra! hn
  rcases lt_or_gt_of_ne h.ne with hl|hl
  · have hj:0<W T:= (hw.symm ▸ mul_pos (Barrier.scale_pos A s) (neg_pos.mpr hl)).trans_le (hm hs.2.le)
    rw [hv] at hj hb
    have hq:=pos_of_mul_pos_right hj (Real.exp_pos _).le
    exact hb.not_ge (mul_le_of_le_one_left hq.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos hl.le hn))))
  have hj:W 0<0:= (hm hs.1).trans_lt (hw.symm ▸ mul_neg_of_pos_of_neg (Barrier.scale_pos A s) (neg_neg_of_pos hl))
  have hq:=Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hl.le hn))
  rw [hv] at hb
  linarith only [hb,mul_le_mul_of_nonpos_right hq hj.le]
theorem Colour.safe (h:Colour u):¬Fall (model u):=by
  rintro ⟨x,hx,ht,hd⟩
  obtain ⟨G,_,hr⟩:=hx.orbit good.1 ht
  obtain ⟨T,hT,z,hz,hp,he,_,hv⟩:=hr.multiplier
  have hc:=home h.1
  have hg:=periodic_guard rot hc.det hr.periodic (hc.surround hr.periodic)
  rw [FourCycles.Confinement.delta_eq hx good.1,hv,sub_nonpos] at hd
  exact hd.not_gt (Real.one_lt_exp_iff.mpr (h.exponent hg hz hT hp he))
end Data
end Chambers.Portico
