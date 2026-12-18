import SecCoast261

/-! The single-saddle, one-direction occupied source
chamber with one cycle and positive rotation. A uniformly
small shift back from the double-root locus avoids infinity
events and reaches the attracting weak side. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
open Node.Elliptic Chambers.Affine
variable {a b h d s r t : ℝ} {f g : Coeff}

theorem Wall.bypass (w : Wall a b h s r t) (hd : 0<d) (hs : d<s)
    (hf : Hopf.approaches f (S a b h d)) (ho : (field f).cycles.encard=1) :
    Hopf.approaches f base := by
  let m := Contact.make a b s t
  obtain ⟨ha,hb,hh,he,_,_⟩ := Contact.start w
  have h₀ (d : ℝ) : m.model 0 d=S a b h d := by rw [Contact.Motion.model,ha,hb,hh]
  have hs' : d<m.D 0 := by rwa [he]
  obtain ⟨c,hc,hend,hroad⟩ := Contact.Motion.transit w
  have hr : m.Road c := ⟨hc.le,fun t ht => ⟨(hroad _ ht).1,(hroad _ ht).2.gap⟩⟩
  have hu := hr.uniform hs'.le ((h₀ d).symm ▸ hf) ho
  have hE : Continuous (fun ε => ell (m.A c) (m.B c) (m.H c) (m.D c-ε)) := by unfold ell;fun_prop
  have hstart := eventually_lt_nhds (sub_pos.mpr hs)
  have hk := hE.continuousAt.eventually_const_lt
    (show 0<ell (m.A c) (m.B c) (m.H c) (m.D c-0) by simpa using hend)
  obtain ⟨ε,hε,hu,hε',hfinal⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    ((hu.and (hstart.and hk)).filter_mono nhdsWithin_le_nhds)).exists
  have hpos : 0<ε := hε
  let F := fun u => m.moved (ε,u)
  have hd' : d≤s-ε := by linarith
  have hfirst : Related f (F 0) := by
    change Related f (m.model 0 (m.D 0-ε))
    rw [he,h₀]
    exact forward w.gap hd' (fun u hu => w.down (hd.le.trans hu.1) (hu.2.trans_lt (sub_lt_self _ hpos))) hf ho
  have hw (u) (ht : u∈Icc 0 c) := (hroad _ ht).2.down (hu _ ht).1.le (sub_lt_self _ hpos)
  have hpath : ∀ g ∈ F '' Icc 0 c, vel g 0=0 ∧ tr g 0=0 ∧ ¬badInfinity g ∧ Traced g := by
    rintro _ ⟨u,ht,rfl⟩
    have hg := (hroad _ ht).2.gap
    have hk : Weak (F u) := hg.weak (hw u ht)
    have hl : falling (F u) := hg.falls (hu _ ht).1
    exact ⟨hk.sole.1,hk.trace,hk.inf,hk.traced_of_protected (hl.testable hk.sole hk.inf) (hu _ ht).2⟩
  have hx : Continuous F := m.moved_cont.comp (continuous_const.prodMk continuous_id)
  have hj := (isPreconnected_Icc (a:=0) (b:=c)).image F hx.continuousOn
  have hc' : c∈Icc 0 c := ⟨hc.le,le_rfl⟩
  have hlast : Related f (F c) :=
    hfirst.wall hj hpath (mem_image_of_mem _ ⟨le_rfl,hc.le⟩) (mem_image_of_mem _ hc')
  have hm : Matched (m.A c) (m.B c) (m.H c) (m.D c-ε) :=
    ⟨hr.last,hw _ hc',(hu _ hc').1,hfinal⟩
  exact hm.reaches.mp (hlast.approaches hm.available)

theorem one_approaches (hf : f ∈ U) (hs : Node.Source f 0) (hr : Wheel.Rotor f)
    (ho : (sizes f 0).2=1) (ha : angularTag f=1) (hl : leadingTag f=0) :
    Hopf.approaches f base := by
  rcases alternative hf hs hr ho ha hl with hh|⟨a,b,h,d,hg,hd,hp,he,hf⟩
  · exact hh
  have hs' : Sole f := ⟨hs.1,hs.2.1,hs.2.2.2⟩
  have hc : (field f).cycles.encard=1 := by
    have he : (field f).cycles=(field f).nest 0 := by
      ext G;exact ⟨fun h => ⟨h,(field_eval _ _).trans hs.1,hs'.surrounds _ h.1⟩,fun h => h.1⟩
    rw [he];exact ho
  rcases obstruction hg hd hp he hf hc with hh|⟨s,r,t,hs,_,hw⟩
  · exact hh
  exact hw.bypass hp hs hf hc

theorem one_join (hf : f∈U) (sf : Node.Source f 0) (rf : Wheel.Rotor f)
    (cf : (sizes f 0).2=1) (af : angularTag f=1) (lf : leadingTag f=0)
    (hg : g∈U) (sg : Node.Source g 0) (rg : Wheel.Rotor g)
    (cg : (sizes g 0).2=1) (ag : angularTag g=1) (lg : leadingTag g=0) :
    JoinedIn U f g :=
  (one_approaches hf sf rf cf af lf).unique (one_approaches hg sg rg cg ag lg)
    (origin ..).1 (origin ..).2.1

end Chambers.SecWeak
