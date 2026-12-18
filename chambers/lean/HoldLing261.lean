import RichRow261
import DuplexSurvival261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a b:Pair} {e:ℝ}
def Ling (a:Pair) := ∃e,|a.β|<e ∧ a.swing.Rider e 1
theorem Ling.absent (h:a.Ling) (hb:0<a.β) : Absent (a.form (-a.β)) (-1,0) := by
  obtain ⟨e,he,hr⟩:=h
  apply Absent.returned
  apply hr.source_clear ((le_abs_self _).trans_lt he)
  · simp [swing,rate]
  simp [swing,rate];linarith only [hb]
theorem Ling.not_pure (h:a.Ling) (hp:a.Pure) : False := by
  obtain ⟨e,he,hr⟩:=h
  obtain ⟨_,_,_,hl,hc⟩:=hp
  have hh:= hc.near (Hopf.cubic hc.zero hc.trace hc.positive hl.ne)
  let F:=fun t:ℝ=>(a.form (-t),((1,0):Plane))
  have hf:Continuous F:=(a.cont.comp continuous_neg).prodMk continuous_const
  have ht:∀ᶠ t in 𝓝[>] a.β, t∈Ioo a.β e:=Ioo_mem_nhdsGT ((le_abs_self _).trans_lt he)
  obtain ⟨t,hq,hk⟩:=(ht.and (((hf.tendsto a.β).eventually hh).filter_mono nhdsWithin_le_nhds)).exists
  have hv:tr (a.form (-t)) (1,0)<0:=by rw [rate];linarith only [hq.1]
  have hz:0<tr (a.swing.form t) (1,0):=by rw [rate];simp [swing];linarith only [hq.1]
  have ha:=hr.showUp hq.2 hz.le
  have hu:=ha.rev.push (a.swing.swing_push t)
  rw [show a.swing.swing=a by simp [swing],unmoved] at hu
  obtain ⟨G,hG,_⟩:=hu.showUp.resolve_left (by rw [field_trace];exact hv.ne)
  have hnil: a.form (-t)∈emptySubset := (hk (a.root hr.sign)).1 (mul_pos_of_neg_of_neg hv hl)
  obtain ⟨z,T,hz,_⟩:=Lift.of_periodic hG
  have hh:(sphereOrbits (a.form (-t))).Nonempty:=⟨_,z,T,hz,rfl⟩
  rw [sphere_eq_liftSet (nonneutral hnil.1),show (field (a.form (-t))).cycles=∅ from hnil.2,image_empty] at hh
  simp at hh
theorem Ling.undark (h:a.Ling) (ha:a.RailData) (hi:angularTag (a.form 0)=1)
    (hb:0<a.β) (hn:a.quantity<0) : ¬AlignMark.descends (a.form (-a.β)) (1,0) :=
  fun hc=>h.not_pure (ha.confined hi hb hn (h.absent hb) hc)
theorem Ling.follows {α:Type*} {l:Filter α} {A:α→Pair} (h:a.Ling)
    (hc:∀e,Tendsto (fun u=>(A u).swing.form e) l (𝓝 (a.swing.form e))) :
    ∀ᶠ u in l,(A u).RailData → (A u).Ling:=by
  obtain ⟨e,he,hr⟩:=h
  have hn (i : ℝ) (hi : i^2=1) : ∀ᶠ t in l,sizes ((A t).swing.form e) (i,0)=sizes (a.swing.form e) (i,0) := by
    filter_upwards [((hc e).prodMk_nhds tendsto_const_nhds).eventually (Capture.mark_constant hr.regular (a.swing.root hi))]
      with t ht
    exact ht ((A t).swing.root hi)
  have hb: ∀ᶠ t in l,|(A t).β|<e:=by
    have hf:Continuous (fun f:Coeff=>|f 10|):=by fun_prop
    have hz:|a.swing.form e 10|<e:=by simpa [form,swing] using he
    filter_upwards [(hc e).eventually (hf.continuousAt.eventually_lt_const hz)] with u hu
    simpa [form,swing] using hu
  filter_upwards [(hc e).eventually (Duet.Hyper.near_join hr.regular),hb,hn 1 hr.sign,hn (-1) (by norm_num)]
    with t hU he h₁ h₂ hg
  have hz:|(A t).swing.β|<e:=by simpa [swing] using he
  exact ⟨e,he,hg.swing,hr.sign,hU.target_mem,(A t).swing.source hz hr.sign,
    by rw [occupied_iff,h₁,←occupied_iff];exact hr.cycle,by rw [h₁];exact hr.alone,
    by rw [occupied_iff,h₂,←occupied_iff];exact hr.vacant⟩
end Chambers.Twin.Pair