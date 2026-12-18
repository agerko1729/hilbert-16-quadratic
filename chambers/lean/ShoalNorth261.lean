import ShoalEnergy261

/-! Separate the active turns from the opposite saddle
    and source, even at their double-root boundary. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
variable {n:Plane}
def Wet (v:Site):=∃ y,y<0∧(decode v).R y<0
theorem Wet.near (h:Wet v) (hq:0<v.1.1):∀ᶠ w in 𝓝 v,Wet w:=by
  obtain ⟨y,hy,he⟩:=h
  exact ((at_R (g:=fun _=>y) hq continuousAt_const hy.ne).eventually_lt_const he).mono fun _ hh=>⟨_,hy,hh⟩

namespace High
variable (h:High (decode v))
include h
theorem warm (he:vel (F v) m=0) (hy:m.2<0):0<tr (F v) m:=by
  have hq:=h.mode.2.2.1
  change 0<tr (Bautin.model _) m
  rw [←Ascend.trace,(null h.mode he).1,Params.trace_nullcline _ hy.ne (by positivity)]
  exact damping h.mode.1 ⟨h.height he,hy⟩
theorem top (he:vel (F v) m=0) (hm:0≤m.2):det (F v) m≠0:=by
  obtain ⟨b,_,_,_,hd,_,_,_,hs⟩:=limiting_mark _ h.bound
  change det (Bautin.model _) m≠0;rw [←Ascend.determinant]
  by_cases e:m=b
  · exact e.symm ▸ hd.ne'
  exact (hs m hm e ((Ascend.evalu ..).trans he)).ne
theorem det_eq (he:vel (F v) m=0):det (F v) m = -m.2*Confinement.slope (decode v) m.2:=by
  change det (Bautin.model _) m=_
  rw [←Ascend.determinant,(null h.mode he).1,Confinement.det_eq _ (Jump.height h.mode m he)]
theorem simple (hw:Wet v):SimpleZeros (F v):=by
  intro m he
  rcases le_or_gt 0 m.2 with hy|hy
  · exact h.top he hy
  obtain ⟨z,hz⟩:=h.turn
  obtain ⟨t,ht,he'⟩:=hw
  have hr: (decode v).R z<0:=(hz.floor ht).trans_lt he'
  have hn:m.2≠z:=fun e=>hr.ne (e ▸ (null h.mode he).2)
  rw [h.det_eq he]
  exact mul_ne_zero (neg_ne_zero.mpr hy.ne) ((lt_or_gt_of_ne hn).elim (fun e=>(hz.left e).ne) (fun e=>(hz.right ⟨e,hy⟩).ne'))
theorem lower_unique (a:Crest v m) (b:Crest v n) (ha:m.2<0) (hb:n.2<0):m=n:=by
  obtain ⟨y,hy⟩:=h.turn
  have hi {w:Plane} (hw:Crest v w) (he:w.2<0):w.2≤y:=by
    by_contra! hn
    exact hw.neg.not_gt ((mul_pos (neg_pos.mpr he) (hy.right ⟨hn,he⟩)).trans_eq (h.det_eq hw.eval).symm)
  obtain ⟨he,he'⟩:=null h.mode a.eval
  obtain ⟨hf,hf'⟩:=null h.mode b.eval
  exact he.trans (by rw [hy.down.injOn (hi a ha) (hi b hb) (he'.trans hf'.symm)];exact hf.symm)
theorem upper_loop (L:Loop (decode v).field):∀t,0<(L.z t).2:=by
  rcases Perko.Chart.half_plane (c:=Saddle.chart (decode v)) L with hu|hl
  · exact hu
  obtain ⟨s,t,hn⟩:=L.moves
  have hh:Trench _ L.z:=⟨h,L.ode,hl⟩
  have he:=hh.closed L.pos L.per
  exact (hn ((he s).trans (he t).symm)).elim
theorem upper {G:Set Plane} (hG:(decode v).field.PeriodicOrbit G) (hs:Surrounds G m):0<m.2:=by
  obtain ⟨z,hz,hmove,⟨T,hT,hper⟩,he⟩:=hG
  let L:Loop (decode v).field:=⟨z,hz,hmove,T,hT,hper⟩
  have hh:Surrounds (Set.range L.z) m:=he.symm ▸ hs
  obtain ⟨t,ht⟩:=(Saddle.hor.surrounds_level hh).1
  exact (h.upper_loop L t).trans (by simpa only [Perko.Chart.height] using ht)
end High

structure North (v:Site) (m:Plane):Prop extends Crest v m where
  side:0<m.2
namespace North
variable (h:North v m) (hw:High (decode v))
include h hw
set_option linter.unusedSectionVars false in
theorem pos:0<m.2:=h.side
theorem form:m=((decode v).xNull m.2,m.2):=(equilibrium_form _ hw.bound (h.pos hw).le ((Ascend.evalu ..).trans h.eval)).2.1
theorem root:(decode v).R m.2=0:=(null hw.mode h.eval).2
theorem rises : 0<slope (decode v) m.2:=by
  have hd: (decode v).field.det m<0:=(Ascend.determinant ..).trans_lt h.neg
  rw [h.form hw,det_eq _ (h.pos hw).ne'] at hd
  exact pos_of_mul_neg_right hd (neg_nonpos.mpr (h.pos hw).le)
theorem above:(decode v).A<m.2:=lt_of_not_ge fun e=>
  (h.rises hw).not_gt (slope_neg _ hw.bound (h.pos hw) (.inl e))
theorem further {y:ℝ} (hy:m.2<y):0<(decode v).R y:=by
  have hs:StrictMonoOn (decode v).R (Ici m.2):=by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx=>(slope_deriv _ ((h.pos hw).trans_le hx).ne').continuousAt.continuousWithinAt
    intro t ht
    have ht':t∈Ici m.2:=interior_subset ht
    have hp:0<t:=(h.pos hw).trans_le ht'
    rw [(slope_deriv _ hp.ne').deriv]
    exact (h.rises hw).trans_le ((slope_increasing _ hw.bound hw.mode.2.1).monotoneOn (h.pos hw) hp ht')
  exact (h.root hw).symm.trans_lt (hs (show m.2≤m.2 from le_rfl) hy.le hy)
theorem unique (k:North v n):m=n:=by
  rcases lt_trichotomy m.2 n.2 with ho|ho|ho
  · exact ((h.further hw ho).ne' (k.root hw)).elim
  · exact (h.form hw).trans (by rw [ho];exact (k.form hw).symm)
  exact ((k.further hw ho).ne' (h.root hw)).elim

end North
end Chambers.Sct.Jump.Shoal
