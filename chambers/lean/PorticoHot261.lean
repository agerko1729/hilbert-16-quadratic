import PorticoAround261
import HingeRim261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles Confinement
variable {S:Set Space}
def Hot (f:Coeff) (K:Set Plane):=∀p∈rim K,vel f p=0→0<tr f p
theorem Hot.band (h:Hot f K) (hr:Corners.Room f 0) (hg:Guard f K):
    ∃ S:Set Space,IsClosed S ∧ closure (inner K)⊆interior (Chambers.Lift.up ⁻¹' S) ∧ Limit.AffineLocal.Expands f S:=by
  let J:=Chambers.Lift.up '' closure (inner K)
  let Z: Set Space:={z|saddle f z ∧ 0<z.2 ∧ tr f (affine z)≤0}
  have hz:Z.Finite:= (Quay.upper (S:=univ) hr.simple hr.inf).finite.subset (by
    intro z hz;exact ⟨hz.1.1,hz.1.2.1⟩)
  have hc:IsCompact J:=hg.compact_inner.image Chambers.Lift.continuous_up
  have hd:J⊆Zᶜ:=by
    rintro w ⟨u,hu,rfl⟩ ⟨hv,hw,hh⟩
    have he:= (finite_zero hw.ne' hv.2.1).2
    rw [Chambers.Lift.affine_up] at he hh
    rcases hg.closure_cases hu with ha|ha
    · have hn:u≠0:=by
        intro he'
        have ht:=(hv.2.2.resolve_right (fun h=>hw.ne' h.1)).2
        rw [Chambers.Lift.affine_up,he'] at ht
        exact ht.not_ge hr.det.le
      exact spin_move (hg.positive ha hn) he
    exact hh.not_gt (h u ha he)
  obtain ⟨U,hu,he,hq⟩:=normal_exists_closure_subset hc.isClosed hz.isClosed.isOpen_compl hd
  refine ⟨closure U,isClosed_closure,fun p hp=>?_,by rw [hr.low];norm_num,?_⟩
  · apply mem_interior_iff_mem_nhds.mpr
    exact Chambers.Lift.continuous_up.continuousAt.preimage_mem_nhds (mem_of_superset (hu.mem_nhds (he (mem_image_of_mem _ hp))) subset_closure)
  intro z hS hzs hw
  have ht:0<tr f (affine z):=lt_of_not_ge fun hn=>hq hS ⟨hzs,hw,hn⟩
  have hv:Chambers.radial f z=0:=by
    have hx:=congrArg Prod.snd hzs.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Chambers.Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero]
  exact mul_pos hw ht
open Ascend.Basin.Vale (passes pace passage)
theorem speed (hx:AnalyticAt ℝ passage ((f,0),x)):pace ((f,0),x)=deriv (Confinement.delta (field f) 0) x:=by
  have ht:=hx.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x (f,(0:Plane))).prodMk (hasDerivAt_id' x))
  exact ht.deriv.symm
theorem Hot.fall (h:Hot f K) (hr:Corners.Room f 0) (hg:Guard f K) (hs:Spark f K)
    (hm:(0:Plane)∈(field f).good) (he:∀p,vel f p=0→tr f p=0→p=0):Fall f:=by
  obtain ⟨S,hS,ha,hb⟩:=h.band hr hg
  obtain ⟨r,hr',hk⟩:=approach hg hr hm hs ha
  let B: Set Coeff:={g|∃u≥r,Lower g u ∧ Limit.AffineLocal.Stays g S (peg u)}
  let F:=𝓝[B] f
  have:F.NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_frequently.mpr hk)
  let l:=Ultrafilter.of F
  have h₀:Tendsto id (l:Filter Coeff) (𝓝 f):=(Ultrafilter.of_le F).trans nhdsWithin_le_nhds
  have hB:∀ᶠg in (l:Filter Coeff),∃u≥r,Lower g u ∧ Limit.AffineLocal.Stays g S (peg u):=
    (Ultrafilter.of_le F) self_mem_nhdsWithin
  obtain ⟨z,hz⟩:=hB.choice
  obtain ⟨x,hx,hu⟩:=Limit.AffineLocal.held hS h₀ (Quay.upper hr.simple hr.inf) (Quay.negative_upper hr.simple hr.inf)
    hr.inf hb (hz.mono fun _ h=>h.2.2)
  have ht:Tendsto z (l:Filter Coeff) (𝓝 x.1):=hx.fst_nhds
  have hp:0<x.1:=hr'.trans_le (ge_of_tendsto ht (hz.mono fun _ h=>h.1))
  have eq:peg x.1=x:=Prod.ext rfl (tendsto_nhds_unique tendsto_const_nhds hx.snd_nhds)
  rcases hu with ⟨hu,hu'⟩|⟨G,hG,hxG⟩
  · rw [he _ hu hu'] at hp;exact (lt_irrefl (0:ℝ) hp).elim
  have hv:0<(jac f 0).1.2:=by
    simpa [Wheel.initial,act,Affine.wedge] using hg.rot (1,0) (by simp)
  have hw:=Hinge.fixed (Hinge.on_rim hG (hr.surround hG) hm hv) hG hp (by rw [Wall.peg_eq,eq];exact hxG)
  have hd:AnalyticAt ℝ passage ((f,0),x.1):=(passes hm.1 hw.1).1
  have hp':ContinuousAt pace ((f,0),x.1):=
    ((show ContDiffAt ℝ 1 passage _ from hd.contDiffAt).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hT:Tendsto (fun g=>((g,(0:Plane)),z g)) (l:Filter Coeff) (𝓝 ((f,0),x.1)):=
    (h₀.prodMk_nhds tendsto_const_nhds).prodMk_nhds ht
  refine ⟨_,hw.1,sub_eq_zero.mp hw.2,(speed hd).symm.trans_le (le_of_tendsto (hp'.tendsto.comp hT) ?_)⟩
  filter_upwards [hz,hT.eventually hd.eventually_analyticAt] with i hi hd
  exact (speed hd).trans_le hi.2.1.2.2
end Chambers.Portico
