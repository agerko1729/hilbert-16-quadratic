import KeelNorm261

/-! Only rays limiting on a neutral orbit or
    a shrinking higher-order weak focus need
    to be tested on a labelled side. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {d:Site}
def Leaks (f:Coeff) (a:Site→Plane) (d:Site) (w:Node×ℝ):=
  Label f w.1.2 ∧ 0<w.2 ∧ Unit a (line d (w.1.2,w.2)) w.1.1
def Shut (f:Coeff) (a:Site→Plane) (v d:Site) (x:ℝ):=∀ᶠ z in 𝓝 ((x,v),0),¬Leaks f a d z
theorem guarded (k:Peak v a)
    (h:∀ x, ((x=0 ∧ (decode v).α=0 ∧ valueS v=0) ∨ Unit a v x) → Shut f a v d x):
    Shield f a v d:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro p hl
  by_contra hn
  have hu:∀ᶠ z in (p:Filter (Site×ℝ)),∃ x,Peak (line d z) a ∧ Leaks f a d ((x,z.1),z.2):=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with z hz
    push Not at hz
    obtain ⟨hh,ht,hk,hg,hu⟩:=hz
    obtain ⟨x,hx⟩:=hg.danger hu
    exact ⟨x,hk,hh,ht,hx⟩
  obtain ⟨r,hr⟩:=hu.choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨x,hx,hh⟩:=border k ((line_move v d).start.mono_left hl) (hr.mono fun _ h=>⟨h.1,h.2.2.2⟩)
  have ht: Tendsto (fun z:Site×ℝ=>((r z,z.1),z.2)) p (𝓝 ((x,v),0)):=
    (hx.prodMk_nhds hi.fst_nhds).prodMk_nhds hi.snd_nhds
  obtain ⟨z,hz,he⟩:=(hr.and (ht.eventually (h x hh))).exists
  exact he hz.2

def InitialSign (f:Coeff) (a:Site→Plane) (v:Site) (x:ℝ):=∀ᶠ z:Node in 𝓝 (x,v),
    Label f z.2 → 0<z.1 → D a z<0
theorem little (k:Peak v a) (hf:Blocked f) (hq:Fade.Quint v):InitialSign f a v 0:=by
  obtain ⟨r,hr,hu⟩:=Shoal.tiny k hq.1
  obtain ⟨y,hy,he⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 r from Ioo_mem_nhdsGT hr).and (Shoal.inward k hq)).exists
  have hl:= (Shoal.ca k (hu.self_of_nhds _ ⟨hy.1,hy.2.le⟩)).eventually_lt_const he
  filter_upwards [continuousAt_fst.eventually_lt_const hy.1,continuousAt_snd.eventually hu,
    continuousAt_snd.eventually hl,continuousAt_snd.eventually k.place] with z hx hh he hg hz hp
  obtain ⟨s,hs⟩:=(hg hz.1.place hz.2.target_mem).linked hz.2 hf.one
  have hv:y≤s:=by
    by_contra! hn
    exact he.not_gt (hs.right hn (fun _ hu=>hh _ ⟨hs.hit.ray.pos.trans_le hu.1,hu.2.trans hy.2.le⟩))
  exact hs.left hp (hx.trans_le hv)

theorem shield_quint (k:Peak v a) (hf:Blocked f) (hq:Fade.Quint v) (hd:fderiv ℝ marginA v d<0):Shield f a v d:=by
  apply guarded k
  rintro x (⟨rfl,_,_⟩|h)
  swap;exact ((Shoal.rises k hq.1 (lowers k h) hq.2.1.ge).ne' hq.2.1).elim
  obtain ⟨H⟩:=(Shoal.Patch.hasTrace k hq).sectionFlow
  have hg:=descend (Norm.analytic k hq H) (Norm.lower k hq H hd)
  have ht:Tendsto (shift d) (𝓝 ((0,v),0)) (𝓝 (0,v)):=by simpa using (shifting d).continuous.tendsto ((0,v),0)
  filter_upwards [hg,continuousAt_fst.eventually (little k hf hq),
    continuousAt_fst.eventually (Norm.physical k hq H),ht.eventually (Norm.physical k hq H)] with z hg hs he hh hl
  rw [shift_eq] at hh
  have hv:=hl.2.2.1.ray.pos
  have hi:D a (z.1.1,line d (z.1.2,z.2))<D a z.1:=
    (hh hv).trans_lt ((mul_lt_mul_of_pos_left (hg hl.2.1) hv).trans_eq (he hv).symm)
  exact (hi.trans (hs hl.1 hv)).ne (sub_eq_zero.mpr hl.2.2.1.fix)

end Chambers.Sct.Jump.Shoal.Keel