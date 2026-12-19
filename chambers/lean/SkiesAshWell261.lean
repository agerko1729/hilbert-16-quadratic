import SkiesAshSlope261
import SkiesAshFit261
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

open Birch (moss moss_eq)
theorem well_ct (h:Sun p):ContinuousAt (fun z:Patch×ℝ=>well (form z.1) z.2) (code p,y):=by
  have hb:1+2*(code p).1.1≠0:=h.bank.ne'
  simp only [well,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t,Basin.form]
  fun_prop (disch:=exact hb)
theorem inner (h:Bank p) (hy:y∈Icc (0:ℝ) 1) (he:well p y≤0):y∈Ioo (0:ℝ) 1:=by
  have hu:0<well p 0:=by
    simp only [well,FourCycles.Confinement.c₂]
    have ht:=h.tpos;have hq:=h.left;have ha:=h.pos
    simp;positivity
  have hv:0<well p 1:=by
    rw [well_val p zero_lt_one,one_pow,one_mul]
    exact (div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
  exact ⟨lt_of_le_of_ne hy.1 (fun hh=>hu.not_ge (hh ▸ he)),lt_of_le_of_ne hy.2 (fun hh=>hv.not_ge (hh ▸ he))⟩
theorem retreats {v:ℝ→ℝ} (hd:deriv v a<0):∀ᶠt in 𝓝[>] a,v t<v a:=by
  have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t=>v a-v t)
    (by rw [deriv_const_sub];exact neg_pos.mpr hd) (sub_self _)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  exact sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hp))))
set_option maxHeartbeats 600000 in
theorem opens (h:Clear v p) (ha:a∈Icc p.A (top p)):side (walk p a) false:=by
  obtain ⟨y,hy,hh⟩:=h.act.2.1.opens
  have hi:=inner h.tree hy hh.le
  let b:=moss p y
  have hb:b<0:=neg_of_mul_neg_right ((moss_eq h.tree.toRest hi.1).symm.trans_lt hh)
    (mul_pos (add_pos h.tree.pos hi.1) (sq_pos_of_pos hi.1)).le
  let S:=Icc p.A a ×ˢ Icc (0:ℝ) 1
  have hs:IsCompact S:=isCompact_Icc.prod isCompact_Icc
  let g:=fun z:Plane=>well (walk p z.1) z.2-(z.1+z.2)*z.2^2*b
  have hv:ContinuousOn g S:=by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have he:=tree h ⟨ht.1,ht.2.trans ha.2⟩
    have hd:ContinuousAt (fun z:Plane=>(code (walk p z.1),z.2)) (t,z):=
      ((walk_ct h.tree ht.1).comp_of_eq (continuousAt_fst (p:=(t,z))) rfl).prodMk continuousAt_snd
    have he:ContinuousAt (fun w:Plane=>well (walk p w.1) w.2) (t,z):=
      (well_ct (y:=z) he.toRest.toSun).comp (f:=fun z:Plane=>(code (walk p z.1),z.2)) hd
    apply ContinuousAt.continuousWithinAt
    exact he.sub (((continuousAt_fst.add continuousAt_snd).mul (continuousAt_snd.pow 2)).mul continuousAt_const)
  let K:=S∩g ⁻¹' Iic 0
  have hk:IsCompact K:=hs.of_isClosed_subset (hv.preimage_isClosed_of_isClosed hs.isClosed isClosed_Iic) inter_subset_left
  have he:(p.A,y)∈K:=by
    refine ⟨⟨⟨le_rfl,ha.1⟩,hy⟩,?_⟩
    change well (walk p p.A) y-(p.A+y)*y^2*b≤0
    rw [back h,moss_eq h.tree.toRest hi.1,sub_self]
  obtain ⟨⟨t,z⟩,⟨⟨ht,hz⟩,hk⟩,hm⟩:=hk.exists_isMaxOn ⟨_,he⟩ continuous_fst.continuousOn
  have hu:Bank (walk p t):=tree h ⟨ht.1,ht.2.trans ha.2⟩
  change well (walk p t) z-(t+z)*z^2*b≤0 at hk
  have ht':0<t:=hu.pos
  have hl:=inner hu hz ((sub_nonpos.mp hk).trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (add_nonneg ht'.le hz.1) (sq_nonneg z)) hb.le))
  have hd:0<(t+z)*z^2:=mul_pos (add_pos ht' hl.1) (sq_pos_of_pos hl.1)
  have he:well (walk p t) z<0:=(sub_nonpos.mp hk).trans_lt (mul_neg_of_pos_of_neg hd hb)
  rw [moss_eq hu.toRest hl.1] at hk
  have hu':moss (walk p t) z≤b:=le_of_mul_le_mul_left (sub_nonpos.mp hk) hd
  rcases (show t≤a from ht.2).eq_or_lt with he'|he'
  · rw [←he'];exact ⟨z,hz,he⟩
  have hr:=retreats (strict h ht.1 hl.1 (hu'.trans_lt hb))
  have hh:=((shift_D p t z).continuousAt.eventually_mem (show Ioo 0 1∈𝓝 (shift p t z t) by rw [shift0];exact Ioo_mem_nhds hl.1 hl.2))
  obtain ⟨u,uh,hs,hu⟩:=((show ∀ᶠu in 𝓝[>] t,u∈Ioo t a from Ioo_mem_nhdsGT he').and ((hh.filter_mono nhdsWithin_le_nhds).and hr)).exists
  rw [shift0] at hu
  have hh:=tree h ⟨ht.1.trans uh.1.le,uh.2.le.trans ha.2⟩
  have hj:(u,shift p t z u)∈K:=by
    refine ⟨⟨⟨ht.1.trans uh.1.le,uh.2.le⟩,Ioo_subset_Icc_self hs⟩,?_⟩
    change well (walk p u) _-_≤0
    rw [moss_eq hh.toRest hs.1]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hu.le.trans hu') (mul_nonneg (add_nonneg hh.pos.le hs.1.le) (sq_nonneg _)))
  exact (uh.1.not_ge (hm hj)).elim
end March
end Chambers.Skies.Median.Haven.Ash