import KeelLabels261

/-! Strict first variations give a uniform path
    for nearby labelled regular fields. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {d:Site} {H:Site→ℝ}
def line (d:Site) (z:Site×ℝ):=z.1+z.2 • d
theorem line_move (v d:Site):Fade.Move v (line d):=by
  refine ⟨?_,.of_forall (fun _=>by simp [line])⟩
  apply ContDiffAt.analyticAt;unfold line;fun_prop
theorem linear (v d:Site):HasDerivAt (fun t:ℝ=>line d (v,t)) d 0:=by
  simpa [line] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add v
theorem speed (h:AnalyticAt ℝ H v):deriv (fun t=>H (line d (v,t))) 0=fderiv ℝ H v d:=
  (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (linear v d) (line_move v d).home.symm).deriv
theorem rising (h:AnalyticAt ℝ H v) (he:0<fderiv ℝ H v d):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),0<z.2 → H z.1<H (line d z):=by
  have hu:deriv (fun t=> -H (line d (v,t))) 0<0:=by
    simpa using neg_neg_of_pos (he.trans_eq (speed h).symm)
  exact ((line_move v d).lower h.neg hu).mono fun _ h ht=>neg_lt_neg_iff.mp (h ht)

def Clears (v d:Site):=¬circuit (F v) ∨ ∃ c:Knot v,∃ p:Board v c,
    0<fderiv ℝ p.gap v B.2 ∧ 0<fderiv ℝ p.gap v d
theorem Clears.safe (hc:Clears v d) (k:Peak v a) (hf:Blocked f):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Label f z.1 → 0<z.2 → Initial (line d z) → ¬circuit (F (line d z)):=by
  have ht:=(line_move v d).start
  rcases hc with hi|⟨c,p,hp,hd⟩
  · exact (ht.eventually (k.well.no_circuit hi)).mono fun _ h _ _ hg=>h hg.well
  filter_upwards [rising p.analytic hd,ht.eventually p.rails,continuousAt_fst.eventually k.place,
    continuousAt_fst.eventually (toward k p hp)] with z hh hr hm hs hl ht hw hn
  obtain ⟨r,hr'⟩:=(hm hl.1.place hl.2.target_mem).linked hl.2 hf.one
  exact ((hs hl.1.well _ hr').trans (hh ht)).ne' ((p.exact_event hr hw.well).mp hn)

def Margin (v d:Site):=0<(decode v).α ∨ fderiv ℝ marginA v d<0
theorem Margin.active (h:Margin v d) (k:Peak v a):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Initial z.1 → 0<z.2 → 0<(decode (line d z)).α:=by
  have hg:=line_move v d
  rcases h with ha|ha
  · exact (hg.start.eventually ((at_alpha k.q k.well.mode.1).eventually_const_lt ha)).mono fun _ h _ _=>h
  have hs:=smooth_margin k.well.mode
  filter_upwards [hg.lower hs ((speed hs).trans_lt ha),hg.start.eventually (range_near k.well.mode)] with z hl hm hi ht
  exact div_pos (neg_pos.mpr ((hl ht).trans (neg_pos.mp ((div_pos_iff_of_pos_right (add_pos one_pos hi.well.mode.1)).mp hi.active)))) (add_pos one_pos hm.1)

def Shield (f:Coeff) (a:Site→Plane) (v d:Site):=∀ᶠ z:Site×ℝ in 𝓝 (v,0),
    Label f z.1 → 0<z.2 → Peak (line d z) a → Frame (line d z) a → F (line d z)∈U
open Inlet.Basin (leave mild leave_near mild_near)
def Room (v:Site):=mild (decode v) ∧ leave (decode v)
theorem Room.near (h:Room v) (hw:High (decode v)):∀ᶠ w in 𝓝 v,Room w:=
  (mild_near hw.mode h.1).and (leave_near hw.mode h.2)
structure Safety (f:Coeff) (a:Site→Plane) (v d:Site):Prop where
  margin:Margin v d
  wet:Frees v d
  room:Room v
  clear:Clears v d
  shield:Shield f a v d

theorem Safety.forward (h:Safety f a v d) (k:Peak v a) (ha:2<v.2.1) (hf:Blocked f):
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᶠ w in 𝓝 v, Label f w → Label f (line d (w,t)):=by
  have hg:=line_move v d
  have ht:∀ᶠ z:Site×ℝ in 𝓝 (v,0),ContinuousAt (F ∘ line d) z ∧
      (Label f z.1 → 0<z.2 → Initial (line d z) ∧ F (line d z)∈U):=by
    filter_upwards [hg.reg.eventually_analyticAt,hg.start.eventually (range_near k.well.mode),
      hg.start.eventually (Shoal.environment k),hg.start.eventually (continuousAt_snd.fst.eventually_const_lt ha),
      h.margin.active k,h.wet,h.clear.safe k hf,h.shield,hg.start.eventually (h.room.near k.well)] with z hc hr hk ha hm hd hi hs hL
    refine ⟨(works hr.2.2.1).comp hc.continuousAt,fun hl ht=>?_⟩
    have hh:=hd (hl.1.wet.damp hl.1.well) ht
    have he:=hm hl.1 ht
    have hv:=hk he.le
    have hn:Initial (line d z):=⟨⟨hv.well,hv.excess,ha,hh,hL.1,hL.2⟩,he⟩
    exact ⟨hn,hs hl ht hv ⟨hv,hh,he,hi hl ht hn⟩⟩
  obtain ⟨T,hT,hp⟩:=Shoal.travel (P:={w |Label f w}) hg (ht.mono fun _ h=>
    ⟨h.1,fun hw ht=>⟨(h.2 hw ht).1.place,(h.2 hw ht).2⟩⟩)
  obtain ⟨R,hR,hr⟩:=Ascend.Motion.duration ht
  filter_upwards [Ioo_mem_nhdsGT hT,Ioo_mem_nhdsGT hR] with t ht hs
  filter_upwards [hp,hr] with w hp hr hw
  exact ⟨((hr t ⟨ht.1.le,hs.2.le⟩).2 hw ht.1).1,hw.2.trans (hp hw hw.2.target_mem _ ⟨ht.1,ht.2.le⟩).2⟩

end Chambers.Sct.Jump.Shoal.Keel