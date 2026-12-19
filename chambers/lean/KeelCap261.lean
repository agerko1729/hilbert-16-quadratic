import KeelSolo261

/-! Periodic rays below a strict saddle-height
    cutoff cannot accumulate at a circuit. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def strip (y:ℝ):Set Space:=roof ∩ {w | w.1.2≤y*w.2}
theorem closed (y:ℝ):IsClosed (strip y):=closed_roof.inter (isClosed_le continuous_fst.snd (continuous_const.mul continuous_snd))
def Low (v:Site) (y:ℝ):=∀ G,(decode v).field.PeriodicOrbit G → ∀ w∈G,w.2≤y
theorem Low.lift (h:Low v y) (k:Hit a v x):Lift.up '' range k.L.z⊆strip y:=by
  rintro _ ⟨w,hw,rfl⟩
  have hu:=h _ k.periodic _ hw
  refine ⟨Bautin.Sky.upper_lift k.upper (mem_image_of_mem _ hw),?_⟩
  rw [←Lift.affine_up w] at hu
  exact (div_le_iff₀ (Wheel.up_pos w)).mp hu

theorem exclude (h:High (decode v)) (hc:North v m) (hy:y<m.2):¬∃ N:Network (F v),N.knots⊆strip y:=by
  rintro ⟨N,hN⟩
  obtain ⟨w,hw⟩:=N.inhabit
  have hp:=N.isSaddle hw
  have ht:=N.interior (infinite_good h.mode) (by rw [tag h.mode];norm_num) w (N.knot_mem hw)
  have hg:Crest v (affine w):=⟨(finite_zero ht.ne' hp.2.1).2,(hp.2.2.resolve_right (fun e=>ht.ne' e.1)).2⟩
  have hs:0≤w.1.2:=(hN hw).1
  have hy':0<(affine w).2:=(div_nonneg hs ht.le).lt_of_ne (Jump.height h.mode _ hg.eval).symm
  rw [hc.unique h ⟨hg,hy'⟩] at hy
  exact hy.not_ge ((div_le_iff₀ ht).mpr (hN hw).2)

variable {ι : Type*} {l : Ultrafilter ι} {b : ι→Site} {e : ι→ℝ}
theorem strip_limit (h:Peak v a) (hk:North v m) (hy:y<m.2) (hb : Tendsto b l (𝓝 v)) (he : ∀ᶠ i in (l:Filter ι),Hit a (b i) (e i))
    (hL : ∀ᶠ i in (l:Filter ι), Low (b i) y) :
    ∃ r,Tendsto e l (𝓝 r) ∧ ((r=0 ∧ (decode v).α=0) ∨ Hit a v r):=by
  let p:=decode v
  let m:=a v
  have ha:=h.smooth.continuousAt.tendsto.comp hb
  have hp : ∀ᶠ i in (l:Filter ι),∃ G,(field (F (b i))).PeriodicOrbit G ∧ launch (a (b i)) (e i)∈G ∧ Lift.up '' G⊆strip y :=by
    filter_upwards [he,hL] with i hi hL
    exact ⟨_,hi.periodic,hi.launch_mem,hL.lift hi⟩
  have hu:=h.well.upper_roof
  have hf:Limit.LocalUpper (F v) (strip y):=⟨hu.finite,fun _ hx hz=>hu.localizes _ hx hz.1⟩
  obtain ⟨x,hx,hk⟩:=Limit.local_periodic (closed y) ((works h.q).tendsto.comp hb)
    hf (exclude h.well hk hy) hp
  let r:=x.1-m.1
  have hr : Tendsto e l (𝓝 r):=by simpa [launch,r,m] using hx.fst_nhds.sub ha.fst_nhds
  have hpos:=ge_of_tendsto hr (he.mono fun _ hi=>hi.ray.pos.le)
  have hy : x.2=m.2:=tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) ha.snd_nhds
  have eq : launch m r=x:=by ext <;>simp [launch,r,hy]
  rcases hk with ⟨hk,ht⟩|⟨G,hG,hxG⟩
  · have hu:=Params.nullcline_of_mark (p:=p) (hy.symm ▸ h.height) ((Ascend.evalu _ _).trans hk)
    have hv:=Params.nullcline_of_mark h.height h.eval
    have heq : x=m:=hu.trans (by rw [hy];exact hv.symm)
    rw [heq] at ht
    exact ⟨r,hr,.inl ⟨by simp [r,heq],h.trace_eq.mp ((Ascend.trace ..).trans ht)⟩⟩
  have hz:=h.surrounds _ hG
  change p.field.PeriodicOrbit G at hG
  have hr' : 0<r:=by
    rcases hpos.eq_or_lt with hh|hh
    swap;exact hh
    rw [←hh] at eq
    have eq' : x=m:=by simpa [launch,show ((0,0):Plane)=0 from rfl] using eq.symm
    obtain ⟨z,hd,hu,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨t,hv⟩ := hxG
    have hk := (show Loop p.field from ⟨z,hd,hu,T,hT,hper⟩).regular t
    exact (hk (by change p.field.eval (z t)=0;rw [hv,eq'];exact h.eval)).elim
  refine ⟨r,hr,.inr ?_⟩
  exact ⟨h.eval,h.height,disk_return hG hz h.eval (horiz p) hr' (eq.symm ▸ hxG) r ⟨hr',le_rfl⟩,
    periodic_fixed hG hz h.eval (horiz p) hr' (eq.symm ▸ hxG)⟩

end Chambers.Sct.Jump.Shoal.Keel