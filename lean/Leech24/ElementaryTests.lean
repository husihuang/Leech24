import Leech24.ElementaryData

/-!
# Kernel checks of the two polynomial identities and the ratio at zero
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial

namespace Elementary

set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

def base : ℤ := ((2^23040:ℕ):ℤ)

theorem atZero : check0 weights = true := by decide +kernel
theorem onLeft : checkP base weights leftCoeffs = true := by decide +kernel
theorem onRight : checkH base weights rightCoeffs = true := by decide +kernel

end Elementary

end
end Leech24.Cert
