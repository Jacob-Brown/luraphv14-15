-- Stub executor/Roblox environment for behaviour comparison.
-- Prepended to BOTH the original obfuscated script and the deobfuscated
-- output, then run under the bundled plain `luau` interpreter. The goal is
-- not to emulate Roblox faithfully; it is to give both sides the same
-- best-effort environment so gross semantic breakage (early error in the
-- output where the original runs clean, completely different print
-- streams) is visible. Anything the stubs cannot emulate lands in the
-- INCONCLUSIVE bucket of the harness, never in MATCH/DIVERGE.
--
-- NOTE: globals are assigned directly, not via _G: the Luau CLI's _G table
-- is readonly ("attempt to modify a readonly table").
math.randomseed(12345)

local mock
local mt = {
	__index = function(_, _)
		return mock
	end,
	__newindex = function(_, _, _)
	end,
	__call = function(_, ...)
		return mock
	end,
	__add = function()
		return mock
	end,
	__sub = function()
		return mock
	end,
	__mul = function()
		return mock
	end,
	__div = function()
		return mock
	end,
	__mod = function()
		return mock
	end,
	__pow = function()
		return mock
	end,
	__unm = function()
		return mock
	end,
	__idiv = function()
		return mock
	end,
	__band = function()
		return mock
	end,
	__bor = function()
		return mock
	end,
	__bxor = function()
		return mock
	end,
	__bnot = function()
		return mock
	end,
	__shl = function()
		return mock
	end,
	__shr = function()
		return mock
	end,
	__concat = function()
		return ""
	end,
	__len = function()
		return 0
	end,
	__eq = function(a, b)
		return a == b
	end,
	__lt = function()
		return false
	end,
	__le = function()
		return false
	end,
	__tostring = function()
		return "mock"
	end,
	__iter = function()
		return function()
			return nil
		end
	end,
}
mock = setmetatable({}, mt)

game = mock
workspace = mock
Workspace = mock
Instance = mock
Vector3 = mock
Vector2 = mock
CFrame = mock
Color3 = mock
UDim2 = mock
UDim = mock
Enum = mock
BrickColor = mock
Rect = mock
Random = mock
DateTime = mock
TweenInfo = mock
NumberSequence = mock
NumberRange = mock
ColorSequence = mock
PhysicalProperties = mock
shared = {}
task = {
	wait = function()
		return 0
	end,
	spawn = function()
	end,
	delay = function()
	end,
	defer = function()
	end,
	cancel = function()
	end,
	status = function()
		return "mock"
	end,
}
typeof = function(value)
	if type(value) == "table" and getmetatable(value) == mt then
		return "Instance"
	end
	return type(value)
end
tick = function()
	return 0
end
wait = function()
	return 0
end
spawn = function()
end
delay = function()
end
local genv = {}
getgenv = function()
	return genv
end
gethui = function()
	return mock
end
identifyexecutor = function()
	return "stub", "0"
end
HttpGet = function()
	return ""
end
request = function()
	return { Success = true, Body = "", StatusCode = 200 }
end
http_request = request
setclipboard = function()
end
toclipboard = function()
end
getconnections = function()
	return {}
end
getsenv = function()
	return genv
end
WARNING = mock
LPH_CRASH = function()
	error("LPH_CRASH")
end
LPH_OBFUSCATED = false
