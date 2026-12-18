import FoldNear261

/-! Exact vacant-row count for two sources without a finite
saddle, together with its time-reversed counterpart. -/
open Set
noncomputable section
namespace Chambers.Twin
open Chambers.Affine Wheel
open Chart.Pair (Free)
variable {f g v : Coeff}

theorem move_nodal {M : Matrix2} {u : Plane} (h : Pushes M u f g)
    (hn : Nonfocal v) (hj : JoinedIn U f v) : ∃ w, Nonfocal w ∧ JoinedIn U g w := by
  have hc : Continuous (change M u) := continuous_iff_continuousAt.mpr
    fun _ => change_contAt continuousAt_const continuousAt_const continuousAt_id h.nonsingular
  have hm := hj.map hc.continuousOn
  rw [(change_spec _ _ _ h.nonsingular).unique h] at hm
  refine ⟨_,frame_nodal (change_spec M u v h.nonsingular) hn,hm.mono ?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact (change_spec _ _ _ h.nonsingular).regular.mpr ha

theorem high_reach (hf : Free f) (hp : profile f = (3,0,2,0)) :
    JoinedIn U f Pair.seed.highTop := by
  obtain ⟨a,e,ha,he,hj⟩ := normalize hf.1 (congrArg (fun h : Profile => h.2.2.1) hp).ge
  obtain ⟨b,hb,hm,he,hk⟩ := a.perturb ha he hj.target_mem
  have hu := hj.trans hk
  have hb' := hf.join hu
  have hr : profile (b.form e) = (3,0,2,0) :=
    (profile_eq (mk_eq_of_joined hu.joined_subtype)).symm.trans hp
  obtain ⟨M,hM⟩ := b.frame_all hb'.1 hr
  obtain ⟨g,N,u,c,hg,hN,hc,hw,hy⟩ :=
    hM.partial_height hb hm he (b.without_of_row hb hb'.1 hr) hb'
  obtain ⟨v,hv,hv'⟩ := c.pass hc hw hy
  obtain ⟨w,hn,hn'⟩ := move_nodal hN.inverse hv hv'
  have hz := (hu.trans hg).trans hn'
  exact hz.trans (pair_nodal hz.target_mem
    ((profile_eq (mk_eq_of_joined hz.joined_subtype)).symm.trans hp) hn)

theorem high_cover : VacantCover (3,0,2,0) 1 :=
  ⟨fun _ => Pair.seed.highTop,fun f h hr => ⟨0,high_reach ⟨f.property,h⟩ hr⟩⟩

theorem high_sources : (vacantRow (3,0,2,0)).encard = 1 := by
  apply high_cover.count
  intro i;fin_cases i;exact Chart.row020

theorem high_sinks : (vacantRow (3,0,0,2)).encard = 1 := by
  apply high_cover.reverse.count
  intro i;fin_cases i;exact Chart.row002

end Chambers.Twin
