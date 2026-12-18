import HoldLarge261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel
variable {P:Base} {K:Set Plane} {t:ℝ}
theorem rim_bounds (h:0<rangeGap P t):∃b:ℝ,∀ᶠ Q in 𝓝 P,∀K, Guard Q.W K → ∀p∈rim K,|line t p|≤b:=by
  obtain ⟨b,hb⟩:=ceiling h
  refine ⟨b,?_⟩
  filter_upwards [hb] with Q hb K hK p hp
  have hc:Continuous (line t):=by unfold line;fun_prop
  have bound (s:ℝ) (hs:s≠0) : ∃q,|line t q|≤b ∧ s*line t p≤s*line t q:=by
    have hv :Continuous (fun x:Plane=>s*line t x):=continuous_const.mul hc
    obtain ⟨q,hq,hm⟩:=hK.compact_rim.exists_isMaxOn ⟨p,hp⟩ hv.continuousOn
    obtain ⟨z,hz,hr,he⟩:=hK.tangent hq
    have hm':IsLocalMax (fun r=>s*line t (z r)) 0:=by
      apply Eventually.of_forall
      intro r; dsimp only; rw [hz];exact hm (he r)
    have h₁:HasDerivAt (fun u=>(z u).1) (vel Q.W (z 0)).1 0 := hr.fst
    have h₂:HasDerivAt (fun u=>(z u).2) (vel Q.W (z 0)).2 0 := hr.snd
    have hd:HasDerivAt (fun r=>s*line t (z r)) (s*line t (vel Q.W (z 0))) 0 :=
      ((h₁.const_mul t).sub h₂).const_mul s
    have he:=hm'.hasDerivAt_eq_zero hd
    rw [hz] at he
    exact ⟨q,hb q ((mul_eq_zero.mp he).resolve_left hs),hm hp⟩
  obtain ⟨q,hq,h₁⟩:=bound 1 one_ne_zero
  obtain ⟨y,hy,h₂⟩:=bound (-1) (by norm_num)
  rw [abs_le] at hq hy ⊢
  constructor <;> linarith only [h₁,h₂,hq.2,hy.1]

theorem confines (h:0<leadResultant P.W):∃B:Set Plane,IsCompact B ∧
    ∀ᶠ Q in 𝓝 P,∀K,Guard Q.W K → closure (Wheel.inner K)⊆B:=by
  obtain ⟨t,ht⟩:=line_choice h
  have hc:Continuous (rangeGap P):=by unfold rangeGap;fun_prop
  have hv:∀ᶠ u in 𝓝[>] t,t<u:= self_mem_nhdsWithin
  obtain ⟨u,hu,hg⟩:=(hv.and ((hc.continuousAt.eventually_const_lt ht).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a,ha⟩:=rim_bounds ht
  obtain ⟨b,hb⟩:=rim_bounds hg
  let x:=fun z:Plane=>(z.2-z.1)/(u-t)
  let G:=fun z:Plane=>(x z,t*x z-z.1)
  let S:=G '' (Icc (-a) a ×ˢ Icc (-b) b)
  let H:=fun w:ℝ×Plane=>w.1 • w.2
  have hi:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).image (show Continuous G by unfold G x;fun_prop)
  refine ⟨insert 0 (H '' (Icc 0 1 ×ˢ S)),((isCompact_Icc.prod hi).image (show Continuous H by unfold H;fun_prop)).insert _,?_⟩
  filter_upwards [ha,hb] with Q ha hb K hK p hp
  rcases eq_or_ne p 0 with rfl|hn
  · exact mem_insert _ _
  obtain ⟨q,hq,r,hr,rfl⟩:=hK.chord hp hn
  have he:x (line t q,line u q)=q.1:=by
    unfold x line;dsimp
    apply (div_eq_iff (sub_pos.mpr hu).ne').mpr;ring
  have hh:q∈S:=by
    refine ⟨(line t q,line u q),⟨abs_le.mp (ha _ hK _ hq),abs_le.mp (hb _ hK _ hq)⟩,?_⟩
    unfold G;rw [he];ext <;> simp [line]
  exact mem_insert_of_mem _ ⟨(r,q),⟨⟨hr.1.le,hr.2⟩,hh⟩,rfl⟩
end Chambers.Sct.Hold