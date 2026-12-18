import HoldSplit261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Twin.Pair
variable {v:Well}
theorem Inlet.sharp (h:v.Inlet) (hl:v.link.Ling) (ha:0≤v.A) : v.Prime := by
  rcases h.lim ha with hs|⟨hs,ht,hr⟩
  · exact (hl.not_pure hs.pure).elim
  rcases hr.lt_or_eq with hz|hz
  · exact ⟨h.toWide.base hs,h.gap,ht.trans (neg_neg_of_pos hs),hz,h.merit⟩
  let V:=v.swell
  have he: ∀ᶠ t in 𝓝 (0:ℝ),(V t).link.RailData → (V t).link.Ling := by
    apply hl.follows
    intro e
    rw [←initial_swell v]
    change ContinuousAt (fun t=>(V t).link.swing.form e) 0
    let s:ℝ:=0
    have hp:ContinuousAt (fun t=>(V t).p) s:=continuousAt_const
    have ha:ContinuousAt (fun t=>(V t).a) s:=continuousAt_const
    have hb:ContinuousAt (fun t=>(V t).b) s:=continuousAt_const
    have hc:ContinuousAt (fun t=>(V t).c) s:=by unfold V Well.swell;fun_prop
    have hg:ContinuousAt (fun t=>(V t).g) s:=continuousAt_const
    have hw:(V s).Wide:=by unfold V s;rw [initial_swell];exact h.toWide
    have hf := hw.sideGap.ne'
    have hd := mul_ne_zero hf hw.step.ne'
    have hn : 2*(V s).b≠0 := mul_ne_zero (by norm_num) hw.left.ne'
    have h₁ : ContinuousAt (fun s => (V s).step) s := by unfold Well.step;fun_prop (disch := exact hn)
    have h₂ : ContinuousAt (fun s => (V s).sideGap) s := by unfold Well.sideGap;fun_prop
    have h₃ : ContinuousAt (fun s => (V s).seed) s := by unfold seed A T;fun_prop
    have h₄ : ContinuousAt (fun s => (V s).tail (V s).seed) s := by unfold tail;fun_prop
    apply continuousAt_pi.mpr
    intro i;fin_cases i <;> simp [link,twin,Twin.Pair.swing,Twin.Pair.form,Well.A] <;> fun_prop (disch := assumption)
  obtain ⟨t,ht,hh,he⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (((h.swell hz hs).and he).filter_mono nhdsWithin_le_nhds)).exists
  have hu:=(hh ht).pure
  exact ((he hu.1).not_pure hu).elim
end Chambers.Flank.Well
namespace Chambers.Twin.Branch
open Chambers.Affine
variable {a:Pair} {e:ℝ}
theorem Survivor.ling (h:Survivor a e): a.swing.Ling :=
  ⟨e,by simpa [Pair.swing] using h.trace,by simpa [Pair.swing] using h.launch⟩
theorem Survivor.reverse_sign (h:Survivor a e) : 0<a.swing.β ∧ a.swing.quantity<0 ∧ angularTag (a.swing.form 0)=1:=by
  obtain ⟨k,hk,hv⟩:=Pair.magnitude h.launch.good
  have hf:a.swing.quantity<0:=by
    apply (Pair.negative_iff h.launch.toRailData.swing.good).mp
    rw [Pair.swing_criterion,hv];exact neg_neg_of_pos (mul_pos hk h.repels)
  have he:Chambers.delta (a.swing.form 0)=Chambers.delta (a.form e):=by
    simp [Chambers.delta,Binary.delta,Pair.swing,Pair.form];ring
  refine ⟨neg_pos.mpr h.side,hf,?_⟩
  change (if 0<Chambers.delta (a.swing.form 0) then 3 else 1)=1
  rw [he];exact h.angle
theorem Survivor.prime (h:Survivor a e) : ∃w:Flank.Well,∃c d:ℝ,
    w.Prime ∧ w.link.Ling ∧ 0<c ∧ 0<d ∧ w.link=a.swing.stretch c d := by
  obtain ⟨hp,hf,ha⟩:=h.reverse_sign
  have hu:=h.launch.toRailData.swing
  obtain ⟨v,k,A,m,r,u,hv,hk,hq,he⟩:=Mixed.pack hu hp ((a.swing.angle_static _ 0).trans ha) hf
  change a.swing=Mixed.model v k A m r u at he
  have hs:=hq.split_of_ling hv hk (he ▸ h.ling)
  obtain ⟨w,c,N,s,hc,_,_⟩:=Mixed.Port.open_split hq.broad hv hk hs
  rw [←Mixed.wall_eq,←he] at hc
  have hi:=hc.inlet hu.good hp hf
  have hh:0≤w.A:=le_of_not_gt fun hn=>h.ling.undark hu ha hp hf (hc.dark hu.good hp hn).2.2.2
  obtain ⟨d,hd,hj⟩:=hc.diagonals hu.good
  have hl:=h.ling.stretched (hi.toWide.twin_rail hi.gap) hc.pos hd hj
  exact ⟨w,c,d,hi.sharp hl hh,hl,hc.pos,hd,hj⟩
end Chambers.Twin.Branch