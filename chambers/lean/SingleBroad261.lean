import SingleMeet261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {m r u A k v : ℝ}
structure Broad (A m r u : ℝ) : Prop where
  width : 1<A
  scale : A<u
  roots : m^2<u
  other : 2*m+r<0
  skew : r≠0

theorem Broad.neg (w : Broad A m r u) (hv : 0<v) (hk : 0<k) :
    delta (wall v k A m r u)<0 := by
  have hs : 0<r^2-2*m*r+u := by nlinarith only [sq_nonneg (r-m),w.roots]
  rw [discriminant (zero_lt_one.trans w.width).ne']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr w.roots)) (sq_pos_of_pos hs)

theorem Broad.full (w : Broad A m r u) (hv : 0<v) (hk : 0<k) :
    (P v k A (r*u) (2*m+r) (u-A+2*m*r)).RailData := by
  have hA := (zero_lt_one.trans w.width).ne'
  refine ⟨good hv hk w.width,?_,?_,?_⟩
  · exact div_ne_zero (mul_ne_zero hk.ne' (mul_ne_zero w.skew ((zero_lt_one.trans w.width).trans w.scale).ne')) hA
  · have he : 0<u*r^2-2*A*m*r+A^2 := by
      nlinarith only [sq_nonneg (m*r-A),mul_pos (sub_pos.mpr w.roots) (sq_pos_of_ne_zero w.skew)]
    apply pos_of_mul_pos_left _ (sq_nonneg A)
    rw [transverse hA];exact mul_pos (mul_pos (mul_pos hv (sq_pos_of_pos hk)) (sub_pos.mpr w.scale)) he
  exact ((Pair.delta_eq _ (v*k*(2*m+r)) 0).trans_ne (w.neg hv hk).ne)


theorem Sector.broad (h : Sector A m r u) : Broad A m r u := ⟨h.width,h.scale,h.roots,h.other,h.skew⟩
namespace Port
theorem open_split (h : Broad A m r u) (hv : 0<v) (hk : 0<k) (hm : 2*m*r<A-1) :
    ∃w c N s,Cabin (wall v k A m r u) w c N s ∧ w.p=(u-A)/(A+r^2-2*m*r) ∧ r*w.g<0 := by
  let L := A+r^2-2*m*r
  let H := (1+r^2)/L
  let b := |r*(H-1)|
  let c := 1/(2*v*k*b)
  let p := raw m r u A L H b
  let N := axes r k L H b
  let s := shift r H b
  let M := act N (1,0)+s
  let Q := act N (-1,0)+s
  have he : A=L-r^2+2*m*r := by unfold L;ring
  have hu : 1+r^2<L := by unfold L;linarith only [hm]
  have hf : 0<1+r^2 := by positivity
  have hl := hf.trans hu
  have hh : 0<H := div_pos hf hl
  have hd : H<1 := (div_lt_one hl).mpr hu
  have hb : 0<b := abs_pos.mpr (mul_ne_zero h.skew (sub_neg.mpr hd).ne)
  have hc : 0<c := one_div_pos.mpr (by positivity)
  have hj : Pushes N s (c • wall v k A m r u) (-p.make) := realize h.width hv hk hl hh hb he rfl
  have hg : |p.g|=1 := by
    change |r*(H-1)/b|=1
    rw [abs_div,abs_of_pos hb]
    exact div_self hb.ne'
  have hm : M.2=1 := upper
  have hq : Q.2<0 := lower hh hd
  have hx (i:ℝ) (hi:i^2=1) : vel p.make (act N (i,0)+s)=0 ∧ 0<det p.make (act N (i,0)+s) := by
    have hz : vel (wall v k A m r u) (i,0)=0 := by rw [←wall_eq];exact Pair.root _ hi
    have hu : vel (-p.make) (act N (i,0)+s)=0 := (Wheel.frame_zeros hj _).mpr ((TraceWall.origin_scale hc.ne').mpr hz)
    rw [Node.neg_vel,neg_eq_zero] at hu
    refine ⟨hu,?_⟩
    rw [←Node.neg_det p.make,(hj.eigenvalues _).2,smul_det,←wall_eq]
    exact mul_pos (sq_pos_of_pos hc) (Pair.regular_axis _ (h.full hv hk).good hi)
  have ht : tr p.make M=0 := by
    have he := (hj.eigenvalues (1,0)).1
    rw [smul_tr,Node.neg_tr,wall,trace₁,mul_zero,neg_eq_zero] at he
    exact he
  have hM := hx 1 (by norm_num)
  have hQ := hx (-1) (by norm_num)
  have hL : Flank.Landing p M Q :=
    ⟨div_neg_of_neg_of_pos (sub_neg.mpr h.scale) hl,gap h.roots hl hh hb he,hM.1,hQ.1,hm.symm ▸ zero_lt_one,hq,hM.2,hQ.2⟩
  obtain ⟨w,hw,hr,he,hm,hq,ha⟩ := hL.seed hg hm ht
  have he' : w.p=(u-A)/L := by
    have hh := congrFun he 3
    rw [Flank.Well.F,w.terms hw.unit] at hh
    change -w.p=(A-u)/L at hh
    field_simp at hh ⊢
    linarith only [hh]
  refine ⟨w,c,N,s,⟨hc,backwards hl hk hh hb,hw,hr,he.symm ▸ hj,hm.symm,hq.symm⟩,he',?_⟩
  rw [ha]
  change r*(r*(H-1)/b)<0
  rw [←mul_div_assoc,←mul_assoc,←pow_two]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.skew) (sub_neg.mpr hd)) hb
end Port
end Chambers.Twin.Branch.Mixed