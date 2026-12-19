import WakePaddle261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

variable {d:Site} {P:Site→Prop}
open Keel (Clears valueS)
def glimpse (P:Site→Prop) (f:Coeff) (v:Site):=∃ᶠz in 𝓝 v,Visit f z ∧ P z
theorem See.glimpse (h:See f v) (hp:∀ᶠ z in 𝓝 v,P z):glimpse P f v:=h.and_eventually hp
theorem glimpse.see (h:glimpse P f v):See f v:=h.mono fun _ h=>h.1
def all (v:Site):=v=v
theorem See.always (h:See f v):Wake.glimpse all f v:=h.glimpse (.of_forall (fun _=>rfl))
theorem see_limit (h:∃ᶠ u in 𝓝 v,See f u):See f v:=by
  by_contra hn
  obtain ⟨_,hh,hi⟩:=(h.and_eventually (eventually_eventually_nhds.mpr (not_frequently.mp hn))).exists
  exact hh hi
theorem glimpse_limit (h:∃ᶠ u in 𝓝 v,glimpse P f u):glimpse P f v:=by
  by_contra hn
  obtain ⟨_,hh,hi⟩:=(h.and_eventually (eventually_eventually_nhds.mpr (not_frequently.mp hn))).exists
  exact hh hi
theorem safe (h:Water v) (ht:Tangent v d) (hc:Clears v d) (k:Peak v w) (ho:One f):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Visit f z.1 → 0<z.2 → High (decode (paddle d z)) → ¬circuit (F (paddle d z)):=by
  have hg:=(move h d).start
  rcases hc with hi|⟨c,p,hp,hd⟩
  · exact (hg.eventually (k.well.no_circuit hi)).mono fun _ h _ _ hi=>h hi
  filter_upwards [rising h ht p.analytic hd,hg.eventually p.rails,continuousAt_fst.eventually k.place,
    continuousAt_fst.eventually (Keel.toward k p hp)] with z hh hr hm hs hl ht hw hn
  obtain ⟨r,hr'⟩:=(hm hl.1 hl.2.target_mem).linked hl.2 ho
  exact ((hs hl.1.2.1 _ hr').trans (hh ht)).ne' ((p.exact_event hr hw).mp hn)
def Shield (P:Site→Prop) (f:Coeff) (w:Site→Plane) (v d:Site):=∀ᶠ z:Site×ℝ in 𝓝 (v,0),
    Visit f z.1 → P z.1 → 0<z.2 → Frame (paddle d z) w → F (paddle d z)∈U
structure Course (P:Site→Prop) (f:Coeff) (w:Site→Plane) (v d:Site):Prop where
  tangent:Tangent v d
  drop:Dropping v d
  clear:Clears v d
  shield:Shield P f w v d
theorem Course.advance (hc:Course P f w v d) (k:Peak v w) (h:Water v) (ho:One f) (he:glimpse P f v):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Shore (paddle d (v,t)) ∧ See f (paddle d (v,t)):=by
  have hg:=move h d
  have hd:=descends hg (falls h hc.tangent hc.drop) h.high
  have ht:∀ᶠ z:Site×ℝ in 𝓝 (v,0),ContinuousAt (F ∘ paddle d) z ∧
      (Visit f z.1 ∧ P z.1 → 0<z.2 → Place (paddle d z) ∧ F (paddle d z)∈U):=by
    filter_upwards [hg.reg.eventually_analyticAt,hg.start.eventually (range_near k.well.mode),
      hg.start.eventually (environment k),hd,safe h hc.tangent hc.clear k ho,hc.shield] with z hr hm hk hd hi hs
    refine ⟨(works hm.2.2.1).comp hr.continuousAt,fun hl ht=>?_⟩
    have hb:=hl.1.1
    have ha:=strong hb hm
    have hh:=hd (hb.2.2.2.1.damp hb.2.1) ht
    have hu:Frame (paddle d z) w:=⟨hk ha.le,hh,ha,hi hl.1 ht (hk ha.le).well⟩
    exact ⟨hu.place,hs hl.1 hl.2 ht hu⟩
  obtain ⟨T,hT,hp⟩:=Shoal.travel (P:={z|Visit f z ∧ P z}) hg ht
  have hx:Tendsto (fun t:ℝ=>(v,t)) (𝓝[>] 0) (𝓝 (v,0)):=tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hf:Damp v:=Damp.limit (he.see.mono (fun _ h=>h.1.2.2.2.1.damp h.1.2.1)) k.q
  filter_upwards [Ioo_mem_nhdsGT hT,hx.eventually hd,(hg.start.comp hx).eventually (environment k),
    hx.eventually hg.reg.eventually_analyticAt] with t ht hh hk hs
  have hw:=weak h d t
  refine ⟨⟨⟨(hk hw.ge).well,(hk hw.ge).excess,hw⟩,hh hf ht.1⟩,?_⟩
  have hi:ContinuousAt (fun u=>paddle d (u,t)) v:=hs.continuousAt.comp (f:=fun u:Site=>(u,t)) (x:=v) (continuousAt_id.prodMk continuousAt_const)
  apply hi.tendsto.frequently
  refine (he.and_eventually hp).mono ?_
  rintro y ⟨hy,hj⟩
  obtain ⟨hu,hh⟩:=hj hy hy.1.2.target_mem _ ⟨ht.1,ht.2.le⟩
  exact ⟨hu,hy.1.2.trans hh⟩
theorem proceed (h:Water v) (d:Site):Tendsto (fun t:ℝ=>paddle d (v,t)) (𝓝[>] 0) (𝓝 v):=
  (move h d).start.comp (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
end Chambers.Sct.Jump.Shoal.Wake
