import AscendTerraceQuintic261

/-! An actual descent through strong triples to the
zero-trace sheet, with two strict interior displacement
signs and both saddle events excluded at the endpoint. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {v : Base} {T E : ℝ}

def depth (p : Params) (v : Base) := height p v/v.1

theorem depth_height (hp : 0<v.1) : height p (lowerE v (depth p v))=0 := by
  rw [lowerE_height,depth,mul_div_cancel₀ _ hp.ne',sub_self]

structure Dock (p : Params) (E : ℝ) (v : Base) : Prop where
  first : p.A≤v.1
  reachable : v∈closure (wideEligible p E)
  height_zero : height p v=0
  signs : ∃ a L R,Dip (fit p v) a L R
  front : ¬Nonempty (Flight (fit p v))
  back : ¬Nonempty (Flight (fit p v).flipped)

theorem WideLast.dock (h : WideLast p E) (hp : LargerSide p) (hs : h.Terrace) :
    ∃ D v,Dock p D v := by
  obtain ⟨T,hT,hg⟩ := h.receding hp hs
  have he : depth p h.u=0 := by
    have hz := (h.focused_of_trace hs.2.1).ceiling_eq
    change ceiling p h.u.1 h.u.2.1=h.u.2.2 at hz
    simp [depth,height,hz]
  have hc : ContinuousAt (depth p) h.u := by
    have hA : h.u.1≠0 := h.range.pos.ne'
    unfold depth height ceiling;fun_prop
  obtain ⟨n,hn,hg⟩ := ((h.near.eventually (hc.eventually_mem (Iio_mem_nhds (he.trans_lt hT)))).and hg).exists
  let v := h.v n
  let r := depth p v
  let u := lowerE v r
  let D := v.2.1-r
  have hw := h.mirror n hp
  have hA : 0<v.1 := hw.pos
  have hα := (wide_alpha hw).mp ((h.nests n).larger_source hw).2
  have hr : 0<r := div_pos hα hA
  have hi : v∈wideEligible p D := ⟨(h.members n).1,sub_le_self _ hr.le,(h.members n).2.2⟩
  obtain ⟨hf,hb⟩ := (h.nests n).lowerE_clear hw (h.beta n) (hs.1 n) hr
  refine ⟨D,u,(h.members n).1,?_,depth_height hA,hg _ ⟨hr,hn.le⟩,hf,hb⟩
  have ht : Continuous (lowerE v) := lowerE_cont.comp (continuous_const.prodMk continuous_id)
  apply mem_closure_of_tendsto ((ht.tendsto r).mono_left (show 𝓝[<] r≤𝓝 r from nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  apply lowerE_follow hp hi (hs.1 n) (sub_le_sub_left ht.2.le _) ht.1
  intro x hx
  have hx' : x<r := hx.2.trans_lt ht.2
  obtain ⟨a,L,R,hh⟩ := hg x ⟨hx.1,hx'.le.trans hn.le⟩
  have hv : 0<height p (lowerE v x) := by
    rw [lowerE_height]
    exact sub_pos.mpr (by linarith only [(lt_div_iff₀ hA).mp hx'])
  exact ⟨a,L,R,hh.strong (larger_fit hp hA) hv⟩

theorem Stack.landing {x : U} {m : Plane} (s : Stack p m) (hp : LargerSide p)
    (hb : 0≤p.β) (hn : (field x).cycles.encard=3) (hj : JoinedIn U x.val (reflect (model p)))
    (ha : ConnectedComponents.mk x∉Bautin.attached) :
    ∃ q : Params, LargerSide q ∧ JoinedIn U x.val (reflect (model q)) ∧
      ¬obstacle q ∧ ∃ E v,Dock q E v := by
  obtain ⟨r,h,hb,⟨s'⟩,hg,ho⟩ := s.avoids hp hb ((reflect_U _).mp hj.target_mem)
  have hr := hj.trans (reflected_path _ hg)
  have hc := (reflected_total hr).trans hn
  obtain ⟨E,hE⟩ := exists_lt (min (sunken r) (min (3*r.C) r.e))
  obtain ⟨he,he',he''⟩ : E<sunken r ∧ E≤3*r.C ∧ E≤r.e :=
    ⟨lt_of_lt_of_le hE (min_le_left _ _),le_min_iff.mp (hE.le.trans (min_le_right _ _))⟩
  obtain ⟨l⟩ := wide_maximize h s' hb hg.target_mem he''
  have hb : ¬l.Clear := fun hh => ha (l.attach h he' hh hr)
  obtain ⟨t,ht⟩ := l.terrace h he he' hb (l.single hc) ho
  exact ⟨r,h,hr,ho,t.dock h ht⟩

end Chambers.Ascend