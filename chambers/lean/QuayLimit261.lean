import QuayStays261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Limit
open Trident (Sound)
variable {S:Set Space} {ι:Type*} {l:Ultrafilter ι} {b:ι→Patch} {e:ι→ℝ} {z:ι→Plane}

def Touch (p:Params) (m:Plane) (x:ℝ):=(x=0 ∧ p.field.trace m=0) ∨ Cross p m x
theorem read (h:Sound p m) (ha:Tendsto z l (𝓝 m)) (he:∀ᶠ i in (l:Filter ι),Cross (Basin.form (b i)) (z i) (e i))
    {x:Plane} (hx:Tendsto (fun i=>launch (z i) (e i)) l (𝓝 x))
    (hk:(vel (model p) x=0 ∧ tr (model p) x=0) ∨ ∃G,(field (model p)).PeriodicOrbit G ∧ x∈G):
    ∃r,Tendsto e l (𝓝 r) ∧ Touch p m r:=by
  let r:=x.1-m.1
  have hr : Tendsto e l (𝓝 r):=by simpa [launch,r] using hx.fst_nhds.sub ha.fst_nhds
  have hpos:=ge_of_tendsto hr (he.mono fun _ hi=>hi.ray.pos.le)
  have hy : x.2=m.2:=tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) ha.snd_nhds
  have eq : launch m r=x:=by ext <;>simp [launch,r,hy]
  rcases hk with ⟨hk,ht⟩|⟨G,hG,hxG⟩
  · have hu:=Params.nullcline_of_mark (p:=p) (hy.symm ▸ h.up) ((Ascend.evalu _ _).trans hk)
    have hv:=Params.nullcline_of_mark h.up h.mark
    have heq : x=m:=hu.trans (by rw [hy];exact hv.symm)
    rw [heq] at ht
    exact ⟨r,hr,.inl ⟨by simp [r,heq],(Ascend.trace ..).trans ht⟩⟩
  have hz:=(room h).surround hG
  change p.field.PeriodicOrbit G at hG
  have hr' : 0<r:=by
    rcases hpos.eq_or_lt with hh|hh
    swap;exact hh
    rw [←hh] at eq
    have eq' : x=m:=by simpa [launch,show ((0,0):Plane)=0 from rfl] using eq.symm
    obtain ⟨z,hd,hu,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨t,hv⟩ := hxG
    have hk := (show Loop p.field from ⟨z,hd,hu,T,hT,hper⟩).regular t
    exact (hk (by change p.field.eval (z t)=0;rw [hv,eq'];exact h.mark)).elim
  refine ⟨r,hr,.inr ?_⟩
  exact ⟨h.mark,h.up,disk_return hG hz h.mark (horiz p) hr' (eq.symm ▸ hxG) r ⟨hr',le_rfl⟩,
    periodic_fixed hG hz h.mark (horiz p) hr' (eq.symm ▸ hxG)⟩


theorem compact (h:Sound p m) (hn:¬circuit (model p)) (hb:Tendsto b l (𝓝 (code p))) (ha:Tendsto z l (𝓝 m))
    (he:∀ᶠ i in (l:Filter ι),Cross (Basin.form (b i)) (z i) (e i)):
    ∃r,Tendsto e l (𝓝 r) ∧ Touch p m r:=by
  have hp:∀ᶠ i in (l:Filter ι),∃ G,(field (model (Basin.form (b i)))).PeriodicOrbit G ∧ launch (z i) (e i)∈G :=
    he.mono fun _ hi=>⟨_,hi.periodic,hi.launch_mem⟩
  have hc:Tendsto (fun i=>model (Basin.form (b i))) l (𝓝 (model p)):=
    (model_cont (v:=code p) h.toArea.toIndex).tendsto.comp hb
  obtain ⟨x,hx,hk⟩:=Limit.periodic_point hc (room h).simple (room h).inf hn hp
  exact read h ha he hx hk

theorem down_limit (h:Sound p m) (hg:0<Trident.G p ∨ ¬circuit (model p)) (hb:Tendsto b l (𝓝 (code p)))
    (ha:Tendsto z l (𝓝 m)) (he:∀ᶠ i in (l:Filter ι),Down (Basin.form (b i)) (z i) (e i)):
    ∃r,Tendsto e l (𝓝 r) ∧ Touch p m r:=by
  rcases hg with hg|hg
  swap;exact compact h hg hb ha (he.mono fun _ h=>h.1)
  obtain ⟨r,hr,hr'⟩:=sunny h hg
  have hs:∀ᶠ i in (l:Filter ι),Limit.AffineLocal.Stays (model (Basin.form (b i))) (band p r) (launch (z i) (e i)):=
    (he.and (hb.eventually (covers h hr))).mono fun _ h=>h.1.stays h.2
  have hc:Tendsto (fun i=>model (Basin.form (b i))) l (𝓝 (model p)):=
    (model_cont (v:=code p) h.toArea.toIndex).tendsto.comp hb
  have hi:=room h
  obtain ⟨x,hx,hk⟩:=AffineLocal.held closed hc (upper hi.simple hi.inf) (negative_upper hi.simple hi.inf)
    hi.inf (hr'.expands h) hs
  exact read h ha (he.mono fun _ h=>h.1) hx hk

def strip (y:ℝ):Set Space:={w | w.1.2≤y*w.2}
def Low (p:Params) (y:ℝ):=∀G,p.field.PeriodicOrbit G→∀w∈G,w.2≤y
theorem exclude (h:Sound p m) (hr:Sunny p r) {a:Plane} (hk:Crest.Tip p a) (hy:y<a.2):
    ¬∃N:Network (model p),N.knots⊆band p r∩strip y:=by
  rintro ⟨N,hN⟩
  obtain ⟨w,hw⟩:=N.inhabit
  have hp:=N.isSaddle hw
  have ht:=N.interior (room h).inf (hr.expands h).1 w (N.knot_mem hw)
  have he: p.field.eval (affine w)=0:=(evalu ..).trans (finite_zero ht.ne' hp.2.1).2
  have hs:0≤(affine w).2:=((fits ht).mp (hN hw).1).1
  have hh:=hr _ (hN hw).1 hp ht
  have hy':0<(affine w).2:=hs.lt_of_ne (axis_zero h.toArea he).1.symm
  rw [←Ascend.trace,Crest.up_trace h.toArea he hy'] at hh
  rw [←hk.only h.toArea (h.toArea.negative_C h.dn) he hh] at hy
  exact hy.not_ge ((div_le_iff₀ ht).mpr (hN hw).2)

theorem strip_limit (h:Sound p m) (hg:0<Trident.G p) {a:Plane} (hk:Crest.Tip p a) (hy:y<a.2)
    (hb:Tendsto b l (𝓝 (code p))) (ha:Tendsto z l (𝓝 m))
    (he:∀ᶠ i in (l:Filter ι),Cross (Basin.form (b i)) (z i) (e i))
    (hh:∀ᶠ i in (l:Filter ι),Low (Basin.form (b i)) y):
    ∃r,Tendsto e l (𝓝 r) ∧ Touch p m r:=by
  obtain ⟨r,hr,hr'⟩:=sunny h hg
  have hS:IsClosed (band p r∩strip y):=closed.inter (isClosed_le continuous_fst.snd (continuous_const.mul continuous_snd))
  have hp:∀ᶠ i in (l:Filter ι),∃ G,(field (model (Basin.form (b i)))).PeriodicOrbit G ∧ launch (z i) (e i)∈G ∧
        Lift.up '' G⊆band p r∩strip y:=by
    filter_upwards [he,hh,hb.eventually (covers h hr)] with i hi hh hc
    refine ⟨_,hi.periodic,hi.launch_mem,fun w hw=>⟨hc _ _ hi hw,?_⟩⟩
    obtain ⟨x,hx,rfl⟩:=hw
    have hu:=hh _ hi.periodic _ hx
    rw [←Lift.affine_up x] at hu
    exact (div_le_iff₀ (Wheel.up_pos x)).mp hu
  have hc:Tendsto (fun i=>model (Basin.form (b i))) l (𝓝 (model p)):=
    (model_cont (v:=code p) h.toArea.toIndex).tendsto.comp hb
  obtain ⟨t,ht,hu⟩:=Limit.local_periodic hS hc (upper (room h).simple (room h).inf) (exclude h hr' hk hy) hp
  exact read h ha he ht hu

end Chambers.Quay
